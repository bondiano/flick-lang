package dev.flick.mobile;

import android.app.Activity;
import android.graphics.Canvas;
import android.graphics.LinearGradient;
import android.graphics.Paint;
import android.graphics.RadialGradient;
import android.graphics.Shader;
import android.graphics.Typeface;
import android.os.Bundle;
import android.os.SystemClock;
import android.view.MotionEvent;
import android.view.View;
import android.widget.TextView;

import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStream;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.charset.StandardCharsets;

public final class MainActivity extends Activity {
    static {
        System.loadLibrary("flick_mobile");
    }

    private static native long create(byte[] image);
    private static native void destroy(long game);
    private static native int pointer(long game, int phase, int x, int y);
    private static native byte[] frame(long game);

    private Board board;

    @Override protected void onCreate(Bundle state) {
        super.onCreate(state);
        // Keep the content view inside the system bars and the display cutout.
        getWindow().setStatusBarColor(0xff000000);
        getWindow().setNavigationBarColor(0xff000000);
        try (InputStream input = getAssets().open("main.fvm")) {
            ByteArrayOutputStream bytes = new ByteArrayOutputStream();
            byte[] buffer = new byte[16384];
            int count;
            while ((count = input.read(buffer)) != -1) bytes.write(buffer, 0, count);
            board = new Board(create(bytes.toByteArray()));
            if (board.game == 0 || !board.readFrame()) throw new IOException("Unable to load main.fvm");
            setContentView(board);
        } catch (IOException error) {
            showError(error.getMessage());
        }
    }

    private void showError(String reason) {
        TextView message = new TextView(this);
        message.setText(reason);
        setContentView(message);
    }

    @Override protected void onPause() {
        if (board != null) board.cancelPointer();
        super.onPause();
    }

    @Override protected void onDestroy() {
        if (board != null && board.game != 0) {
            destroy(board.game);
            board.game = 0;
        }
        super.onDestroy();
    }

    private final class Board extends View {
        // Operations and wire format follow flick_mobile_frame in flick_vm.h.
        private static final int DISK = 0, RING = 1, LINE = 2, BOX = 3, LABEL = 4, SKY = 5, GLOW = 6;
        private final Typeface serif = Typeface.create(Typeface.SERIF, Typeface.BOLD);
        private final Paint paint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private static final int DOWN = 0, MOVE = 1, UP = 2, CANCEL = 3;
        private static final int CHANGED = 1, TAPPED = 2;
        private long game;
        private ByteBuffer commands;
        private int width, height;
        private float scale, left, top;
        private float pulseX, pulseY;
        private long pulseEnd;

        Board(long game) {
            super(MainActivity.this);
            this.game = game;
            paint.setTextAlign(Paint.Align.CENTER);
            paint.setStrokeCap(Paint.Cap.ROUND);
        }

        // Keep the frame across redraws. Only a new event crosses JNI.
        private boolean readFrame() {
            byte[] data = frame(game);
            if (data == null || data.length < 8) return false;
            commands = ByteBuffer.wrap(data).order(ByteOrder.LITTLE_ENDIAN);
            width = commands.getInt();
            height = commands.getInt();
            return width > 0 && height > 0;
        }

        @Override protected void onSizeChanged(int w, int h, int oldW, int oldH) {
            cancelPointer();
            scale = Math.min((float) w / width, (float) h / height);
            left = (w - width * scale) / 2;
            top = (h - height * scale) / 2;
        }

        @Override public void onWindowFocusChanged(boolean hasFocus) {
            super.onWindowFocusChanged(hasFocus);
            if (!hasFocus) cancelPointer();
        }

        private void cancelPointer() {
            if (game != 0 && pointer(game, CANCEL, 0, 0) == CHANGED) refresh();
        }

        @Override public boolean onTouchEvent(MotionEvent event) {
            if (game == 0 || scale <= 0) return false;
            int phase;
            switch (event.getActionMasked()) {
                case MotionEvent.ACTION_DOWN: phase = DOWN; break;
                case MotionEvent.ACTION_MOVE: phase = MOVE; break;
                case MotionEvent.ACTION_UP: phase = UP; break;
                default: phase = CANCEL; break;
            }
            if (phase == CANCEL || event.getPointerCount() != 1) {
                cancelPointer();
                return true;
            }

            // A batch can include corners. Preserve them and copy just the final frame.
            boolean changed = false;
            for (int i = 0; i < event.getHistorySize(); i++) {
                changed |= sample(MOVE, event.getHistoricalX(i), event.getHistoricalY(i)) == CHANGED;
            }
            int result = sample(phase, event.getX(), event.getY());
            if (result == TAPPED) {
                pulseX = (event.getX() - left) / scale;
                pulseY = (event.getY() - top) / scale;
                pulseEnd = SystemClock.uptimeMillis() + 240;
                performClick();
            }
            if (changed || result == CHANGED || result == TAPPED) refresh();
            return true;
        }

        private int sample(int phase, float x, float y) {
            return pointer(game, phase, (int)Math.floor((x - left) / scale),
                    (int)Math.floor((y - top) / scale));
        }

        private void refresh() {
            if (readFrame()) invalidate();
            else showError("Unable to update main.fvm");
        }

        @Override public boolean performClick() {
            super.performClick();
            return true;
        }

        @Override protected void onDraw(Canvas canvas) {
            if (game == 0 || scale <= 0) return;
            canvas.save();
            canvas.translate(left, top);
            canvas.scale(scale, scale);
            int offset = 8;
            while (commands.limit() - offset >= 32) {
                int op = commands.getInt(offset), length = commands.getInt(offset + 28);
                int start = offset + 32;
                if (length < 0 || length > commands.limit() - start) break;
                String text = op == LABEL ? new String(commands.array(), start, length,
                    StandardCharsets.UTF_8) : null;
                shape(canvas, op, commands.getInt(offset + 4), commands.getInt(offset + 8),
                    commands.getInt(offset + 12), commands.getInt(offset + 16),
                    commands.getInt(offset + 20), commands.getInt(offset + 24), text);
                offset = start + length;
            }
            float remaining = (pulseEnd - SystemClock.uptimeMillis()) / 240f;
            if (remaining > 0) {
                paint.setStyle(Paint.Style.STROKE);
                paint.setStrokeWidth(1.5f);
                paint.setARGB((int)(160 * remaining), 255, 255, 255);
                canvas.drawCircle(pulseX, pulseY, 32 - 24 * remaining, paint);
                postInvalidateOnAnimation();
            }
            canvas.restore();
        }

        private void shape(Canvas canvas, int kind, int x, int y, int a, int b, int size,
                           int color, String text) {
            paint.setStyle(Paint.Style.FILL);
            paint.setColor(color);
            switch (kind) {
                case DISK:
                    canvas.drawCircle(x, y, a, paint);
                    break;
                case RING:
                    paint.setStyle(Paint.Style.STROKE);
                    paint.setStrokeWidth(size);
                    canvas.drawCircle(x, y, a, paint);
                    break;
                case LINE:
                    paint.setStrokeWidth(size);
                    canvas.drawLine(x, y, a, b, paint);
                    break;
                case BOX:
                    canvas.drawRoundRect(x, y, x + a, y + b, size, size, paint);
                    break;
                case LABEL:
                    paint.setTextSize(a);
                    paint.setTypeface(b == 2 ? serif : b == 1 ? Typeface.DEFAULT_BOLD : Typeface.DEFAULT);
                    float baseline = y - (paint.ascent() + paint.descent()) / 2;
                    canvas.drawText(text, x, baseline, paint);
                    break;
                case SKY:
                    paint.setAlpha(255);
                    paint.setShader(new LinearGradient(0, y, 0, b, color, 0xff000000 | size,
                        Shader.TileMode.CLAMP));
                    canvas.drawPaint(paint);
                    paint.setShader(null);
                    break;
                case GLOW:
                    if (a <= 0) break;
                    paint.setAlpha(255);
                    paint.setShader(new RadialGradient(x, y, a, color, color & 0x00ffffff,
                        Shader.TileMode.CLAMP));
                    canvas.drawCircle(x, y, a, paint);
                    paint.setShader(null);
                    break;
            }
        }
    }
}
