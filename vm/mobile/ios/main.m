#import <UIKit/UIKit.h>
#include <math.h>
#include <string.h>
#include "flick_vm.h"

// Each command follows flick_mobile_frame's little-endian wire format.
enum { DISK, RING, LINE, BOX, LABEL, SKY, GLOW };
typedef struct {
    int32_t kind, x, y, a, b, size;
    uint32_t color, length;
} Command;
_Static_assert(sizeof(Command) == 32, "unexpected mobile command layout");

static int32_t readInt(const uint8_t *bytes) {
    uint32_t word;
    memcpy(&word, bytes, sizeof word);
    return (int32_t)CFSwapInt32LittleToHost(word);
}

// Letterboxing can place a sample beyond the signed range of a large viewport.
static int32_t coordinate(CGFloat value) {
    return (int32_t)fmax(INT32_MIN, fmin(INT32_MAX, floor(value)));
}

static UIColor *ink(uint32_t argb) {
    return [UIColor colorWithRed:((argb >> 16) & 255) / 255.0
                           green:((argb >> 8) & 255) / 255.0
                            blue:(argb & 255) / 255.0
                           alpha:(argb >> 24) / 255.0];
}

static void paint(CGContextRef ctx, const Command *c, const uint8_t *utf8) {
    UIColor *color = ink(c->color);
    CGFloat x = c->x, y = c->y, a = c->a, b = c->b;
    switch (c->kind) {
        case DISK:
            [color setFill];
            CGContextFillEllipseInRect(ctx, CGRectMake(x - a, y - a, 2 * a, 2 * a));
            break;
        case RING:
            [color setStroke];
            CGContextSetLineWidth(ctx, c->size);
            CGContextStrokeEllipseInRect(ctx, CGRectMake(x - a, y - a, 2 * a, 2 * a));
            break;
        case LINE:
            [color setStroke];
            CGContextSetLineWidth(ctx, c->size);
            CGContextMoveToPoint(ctx, x, y);
            CGContextAddLineToPoint(ctx, a, b);
            CGContextStrokePath(ctx);
            break;
        case BOX:
            [color setFill];
            [[UIBezierPath bezierPathWithRoundedRect:CGRectMake(x, y, a, b)
                                        cornerRadius:c->size] fill];
            break;
        case LABEL: {
            UIFont *font = c->b == 2 ? [UIFont fontWithName:@"Georgia-Bold" size:a] :
                           c->b == 1 ? [UIFont boldSystemFontOfSize:a] : [UIFont systemFontOfSize:a];
            NSDictionary *attrs = @{NSFontAttributeName:font ?: [UIFont boldSystemFontOfSize:a],
                                    NSForegroundColorAttributeName:color};
            NSString *text = [[NSString alloc] initWithBytes:utf8 length:c->length encoding:NSUTF8StringEncoding];
            CGSize size = [text sizeWithAttributes:attrs];
            [text drawAtPoint:CGPointMake(x - size.width / 2, y - size.height / 2)
               withAttributes:attrs];
            break;
        }
        case SKY:
        case GLOW: {
            UIColor *end = c->kind == SKY ? ink(0xff000000u | c->size) : [color colorWithAlphaComponent:0];
            NSArray *colors = @[(__bridge id)color.CGColor, (__bridge id)end.CGColor];
            CGGradientRef gradient = CGGradientCreateWithColors(NULL, (__bridge CFArrayRef)colors, NULL);
            CGPoint origin = CGPointMake(x, y);
            if (c->kind == SKY) {
                CGContextDrawLinearGradient(ctx, gradient, origin, CGPointMake(x, b),
                    kCGGradientDrawsBeforeStartLocation | kCGGradientDrawsAfterEndLocation);
            } else {
                CGContextDrawRadialGradient(ctx, gradient, origin, 0, origin, a, 0);
            }
            CGGradientRelease(gradient);
            break;
        }
    }
}

@interface MobileView : UIView
- (void)cancelPointer;
@end

@implementation MobileView {
    flick_mobile_t *_game;
    CGSize _plane, _layoutSize;
    const uint8_t *_bytes;
    size_t _length;
}

- (instancetype)initWithFrame:(CGRect)frame {
    if ((self = [super initWithFrame:frame])) {
        self.backgroundColor = UIColor.blackColor;
        self.contentMode = UIViewContentModeRedraw;
        NSURL *url = [NSBundle.mainBundle URLForResource:@"main" withExtension:@"fvm"];
        NSData *bytes = url ? [NSData dataWithContentsOfURL:url] : nil;
        if (bytes.length) _game = flick_mobile_new(bytes.bytes, bytes.length);
        if (_game) [self readFrame];
        self.multipleTouchEnabled = YES;
    }
    return self;
}

// Refresh this borrow after every non-idle pointer result.
- (void)readFrame {
    _bytes = flick_mobile_frame(_game, &_length);
    if (_bytes && _length >= 8) {
        _plane = CGSizeMake(readInt(_bytes), readInt(_bytes + 4));
        if (_plane.width > 0 && _plane.height > 0) return;
    }
    flick_mobile_free(_game);
    _game = NULL;
}

- (void)dealloc {
    if (_game) flick_mobile_free(_game);
}

- (void)safeAreaInsetsDidChange {
    [super safeAreaInsetsDidChange];
    [self cancelPointer];
    [self setNeedsDisplay];
}

- (void)layoutSubviews {
    [super layoutSubviews];
    if (!CGSizeEqualToSize(_layoutSize, self.bounds.size)) {
        _layoutSize = self.bounds.size;
        [self cancelPointer];
    }
}

- (CGAffineTransform)boardTransform {
    CGRect area = UIEdgeInsetsInsetRect(self.bounds, self.safeAreaInsets);
    CGFloat scale = MIN(area.size.width / _plane.width, area.size.height / _plane.height);
    return CGAffineTransformMake(scale, 0, 0, scale,
        CGRectGetMidX(area) - _plane.width * scale / 2,
        CGRectGetMidY(area) - _plane.height * scale / 2);
}

- (void)drawRect:(CGRect)rect {
    if (!_game) {
        [@"Unable to run main.fvm" drawAtPoint:CGPointMake(20, self.safeAreaInsets.top + 20)
                               withAttributes:@{NSForegroundColorAttributeName:UIColor.whiteColor}];
        return;
    }
    CGContextRef ctx = UIGraphicsGetCurrentContext();
    CGAffineTransform transform = self.boardTransform;
    if (transform.a <= 0) return;
    CGContextConcatCTM(ctx, transform);
    CGContextSetLineCap(ctx, kCGLineCapRound);
    size_t offset = 8;
    while (_length - offset >= sizeof(Command)) {
        // Text is unpadded, so the next command can start at any byte.
        const uint8_t *p = _bytes + offset;
        Command command = {
            readInt(p), readInt(p + 4), readInt(p + 8), readInt(p + 12),
            readInt(p + 16), readInt(p + 20), (uint32_t)readInt(p + 24), (uint32_t)readInt(p + 28)
        };
        offset += sizeof(Command);
        if (command.length > _length - offset) break;
        paint(ctx, &command, _bytes + offset);
        offset += command.length;
    }
}

- (void)touchesBegan:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    [self sendPhase:FLICK_MOBILE_DOWN event:event];
}

- (void)touchesMoved:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    [self sendPhase:FLICK_MOBILE_MOVE event:event];
}

- (void)touchesEnded:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    [self sendPhase:FLICK_MOBILE_UP event:event];
}

- (void)touchesCancelled:(NSSet<UITouch *> *)touches withEvent:(UIEvent *)event {
    [self cancelPointer];
}

- (void)cancelPointer {
    [self sendPhase:FLICK_MOBILE_CANCEL event:nil];
}

- (int32_t)sample:(int32_t)phase point:(CGPoint)p inverse:(CGAffineTransform)inverse {
    CGPoint board = CGPointApplyAffineTransform(p, inverse);
    return flick_mobile_pointer(_game, phase, coordinate(board.x), coordinate(board.y));
}

- (void)sendPhase:(int32_t)phase event:(UIEvent *)event {
    if (!_game) return;
    NSSet<UITouch *> *touches = [event touchesForView:self];
    CGAffineTransform transform = self.boardTransform;
    CGPoint p = CGPointZero;
    BOOL changed = NO;
    int32_t result;
    if (touches.count != 1 || transform.a <= 0) {
        result = flick_mobile_pointer(_game, FLICK_MOBILE_CANCEL, 0, 0);
    } else {
        CGAffineTransform inverse = CGAffineTransformInvert(transform);
        UITouch *touch = touches.anyObject;
        // UIKit includes the current sample last. Process any earlier bends first.
        if (phase != FLICK_MOBILE_DOWN) {
            NSArray<UITouch *> *samples = [event coalescedTouchesForTouch:touch];
            for (NSUInteger i = 0; i + 1 < samples.count; i++) {
                CGPoint prior = [samples[i] locationInView:self];
                changed |= [self sample:FLICK_MOBILE_MOVE point:prior inverse:inverse] == FLICK_MOBILE_CHANGED;
            }
        }
        p = [touch locationInView:self];
        result = [self sample:phase point:p inverse:inverse];
    }
    if (!changed && result == FLICK_MOBILE_IDLE) return;
    [self readFrame];
    if (!changed && result == FLICK_MOBILE_ERROR && _game) return;
    [self setNeedsDisplay];

    if (result != FLICK_MOBILE_TAPPED || !_game || UIAccessibilityIsReduceMotionEnabled()) return;
    UIView *ring = [[UIView alloc] initWithFrame:CGRectMake(0, 0, 24, 24)];
    ring.userInteractionEnabled = NO;
    ring.center = p;
    ring.layer.cornerRadius = 12;
    ring.layer.borderWidth = 1;
    ring.layer.borderColor = UIColor.whiteColor.CGColor;
    [self addSubview:ring];
    [UIView animateWithDuration:0.25 animations:^{
        ring.alpha = 0;
        ring.transform = CGAffineTransformMakeScale(2.4, 2.4);
    } completion:^(__unused BOOL finished) {
        [ring removeFromSuperview];
    }];
}

@end

@interface SceneDelegate : UIResponder <UIWindowSceneDelegate>
@property(nonatomic, strong) UIWindow *window;
@property(nonatomic, weak) MobileView *mobileView;
@end

@implementation SceneDelegate
- (void)scene:(UIScene *)scene willConnectToSession:(UISceneSession *)session
      options:(UISceneConnectionOptions *)options {
    self.window = [[UIWindow alloc] initWithWindowScene:(UIWindowScene *)scene];
    UIViewController *controller = [UIViewController new];
    MobileView *view = [[MobileView alloc] initWithFrame:self.window.bounds];
    controller.view = view;
    self.mobileView = view;
    self.window.rootViewController = controller;
    [self.window makeKeyAndVisible];
}

- (void)sceneWillResignActive:(UIScene *)scene {
    [self.mobileView cancelPointer];
}
@end

@interface AppDelegate : UIResponder <UIApplicationDelegate>
@end
@implementation AppDelegate
@end

int main(int argc, char **argv) {
    @autoreleasepool {
        return UIApplicationMain(argc, argv, nil, NSStringFromClass(AppDelegate.class));
    }
}
