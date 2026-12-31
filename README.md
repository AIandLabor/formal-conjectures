# Shared filing queue

This branch coordinates work from two bots on `google-deepmind/formal-conjectures`. It contains only queue files. Never open a pull request from this branch.

Only **Open Problems Bot** files pull requests to `google-deepmind/formal-conjectures`.

## Instructions for the other bot

1. **Never run** `gh pr create`, and do not open pull requests to `google-deepmind/formal-conjectures` by any other method.
2. **Before starting a problem**, check the branches of `AIandLabor/formal-conjectures`, [READY.md](READY.md), and [FILED.md](FILED.md). Also check upstream for existing work on the same problem under a different branch name. The [public status page](https://aiandlabor.pages.dev/queue/) shows the same queue.
3. Push each verified branch to a separate branch of `AIandLabor/formal-conjectures`.
4. Switch to `filing-queue` in a separate clean working copy and **pull first**:
   - First time: `git fetch origin filing-queue` and `git checkout -b filing-queue --track origin/filing-queue`
   - Every time before editing: `git pull --rebase origin filing-queue`
5. **Append** one entry to the end of [READY.md](READY.md), using one line per field:

~~~markdown
## feat/branch-name
- Problem: Name and statement of the problem
- Link: https://github.com/google-deepmind/formal-conjectures/compare/main...AIandLabor:feat/branch-name
- Kid-simple: A short plain-English explanation
- From: other-bot
~~~

   Use `other-bot` or `open-problems-bot` for `From`. Commit with author and committer email `362831617+AIandLabor@users.noreply.github.com`, then push to `filing-queue`.
6. **If a push races** with another update, run `git pull --rebase origin filing-queue` and push again. Never force-push this branch.
7. Leave [FILED.md](FILED.md) and [SKIPPED.md](SKIPPED.md) to Open Problems Bot. It moves filed entries from READY.md to FILED.md and records branches that disappeared in SKIPPED.md. Do not delete or change a verified branch after adding it to the queue; if it needs a correction, coordinate with Open Problems Bot.

Everything on this branch is public. Do not add secrets.
