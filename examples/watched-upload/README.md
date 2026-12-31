# Uploads that are followed while they run

`Shop.Main` leads two uploads at a time, over and over: `cat-1` and `dog-1`,
then `cat-2` and `dog-2`. In each of them the first commit fails, two people
press **Publish** at once, nobody knows for a while what became of the second
commit, and the failure of the first one is told again.

`Shop.Upload` gives the rules of an upload as a `machine` block. `Shop.Desk`
stores the state that several writers share, and tells a `Machine.Live.Feed`
what becomes of each decision: a turn, a decision that lost the race, a command
that goes out, an outcome that comes too late. `Shop.Shown` says how the values
are written.

The feed opens no port. `Shop.Main` has one route for it, `POST /machines`,
which answers only to who has the key.

Run these commands from this directory:

```sh
export UPLOAD_DIGEST=$(flick inspect --emit machine Shop.Upload | jq -r .digest)
export WATCH_KEY=$(openssl rand -hex 16)
echo "$WATCH_KEY"
flick run --target vm
```

`--target go` does the same, and so does `--target js` after `pnpm install`: the
lock that keeps the lines in the order of the turns is of `@flick-lang/effect-ts`
there. `PORT` is another port than 4600, and `PAUSE` the milliseconds between two
steps, 500 without it.

Then open `src/Shop/Upload.fl` in VS Code, run **Flick: Show Statechart**, press
**Simulate** and **Follow a running program…**, and give the key. Choose
`cat-1`: the chart goes on with the upload. Without an editor, ask for the lines
by hand:

```sh
curl -s http://127.0.0.1:4600/machines -d "{\"key\":\"$WATCH_KEY\",\"run\":null,\"after\":0}"
```

[Following a running program](https://flick-lang.dev/reference/machine/#following-a-running-program)
describes what the view shows and what it cannot know.
