import Formal.Simulation.Upload.World

/-!
# The uploader of `examples/traced-upload` follows its machine

`follows` proves it for every run, on a disk that never does a rename that was
looked for and not found (`Disk.fencing`). `goes` says that the hidden steps
of the uploader come to an end, and `may_give_up` and `may_look` that it can do
what the machine asks fairness of.
-/

namespace Flick.Simulation.Upload

theorem World.put_at {s : World} {i j : Nat} {p q : Place}
    (h : (s.put i p).places[j]? = some q) : (i = j ∧ q = p) ∨ (i ≠ j ∧ s.places[j]? = some q) := by
  simp only [World.put, List.getElem?_set] at h
  split at h
  · rename_i hij
    split at h
    · exact .inl ⟨hij, (Option.some.inj h).symm⟩
    · simp at h
  · rename_i hij
    exact .inr ⟨hij, h⟩

/-- A change of a rename that nobody waits for any more, or that stays as it
is for the one who waits, keeps what the uploader keeps to. -/
theorem World.Ok.put {s : World} (h : s.Ok) {i : Nat} {p q : Place} (hp : s.places[i]? = some p)
    (hq : q.live → p.live) (hw : i = 0 → s.stage = .waiting → p ≠ .moved ∧ q ≠ .moved ∧ q ≠ .answered) :
    (s.put i q).Ok where
  one j r hr hl := by
    rcases World.put_at hr with ⟨rfl, rfl⟩ | ⟨_, hr⟩
    · exact h.one i p hp (hq hl)
    · exact h.one j r hr hl
  waiting hs := by
    have hs' : s.stage = .waiting := hs
    by_cases hi : i = 0
    · subst hi
      obtain ⟨hp', hq1, hq2⟩ := hw rfl hs'
      rcases h.waiting hs' with ⟨hm, _⟩ | ⟨_, _, _, _, hst⟩
      · rw [hp] at hm
        exact absurd (Option.some.inj hm) hp'
      · refine .inr ⟨q, ?_, hq1, hq2, hst⟩
        have := (List.getElem?_eq_some_iff.mp hp).1
        simp [World.put, this]
    · have h0 : (s.put i q).places[0]? = s.places[0]? := by
        simp [World.put, hi]
      rw [h0]
      exact h.waiting hs'
  before hs := h.before hs
  live r hr hl := by
    rcases World.put_at hr with ⟨rfl, rfl⟩ | ⟨_, hr⟩
    · exact h.live p hp (hq hl)
    · exact h.live r hr hl

theorem project_put (s : World) (i : Nat) (p : Place) : (s.put i p).project = s.project := by
  simp only [World.project, World.put, List.length_set]

theorem project_stage (s : World) (g : Stage) :
    { s with stage := g }.project = { s.project with phase := g.phase } := rfl

theorem project_fence (s : World) (d : Disk) : (s.fence d).project = s.project := by
  simp only [World.fence]
  split
  · exact project_put ..
  · rfl

/-- Without a live rename nothing is left for the disk to do. -/
theorem World.Ok.rest {s s' : World} (_ : s.Ok) (hs : s'.stage ≠ .waiting ∧ s'.stage ≠ .lost)
    (hl : ∀ (i : Nat) (p : Place), s'.places[i]? = some p → p.live = false)
    (hb : s'.stage = .open_ ∨ s'.stage = .closed → ¬ s'.stored) : s'.Ok where
  one i p hp hv := by simp [hl i p hp] at hv
  waiting h := absurd h hs.1
  before := hb
  live p hp hv := by simp [hl 0 p hp] at hv

/-- While nobody waits, no rename is live. -/
theorem World.Ok.quiet {s : World} (h : s.Ok) (hs : s.stage ≠ .waiting ∧ s.stage ≠ .lost) :
    ∀ (i : Nat) (p : Place), s.places[i]? = some p → p.live = false := by
  intro i p hp
  cases hv : p.live with
  | false => rfl
  | true => rcases (h.one i p hp hv).2 with h | h <;> simp_all

/-- Only the last rename was live, and now it is not. -/
theorem World.Ok.last {s : World} (h : s.Ok) {q : Place} (hq : q.live = false) :
    ∀ (i : Nat) (p : Place), (s.put 0 q).places[i]? = some p → p.live = false := by
  intro i p hp
  rcases World.put_at hp with ⟨_, rfl⟩ | ⟨hi, hp⟩
  · exact hq
  · cases hv : p.live with
    | false => rfl
    | true => exact absurd (h.one i p hp hv).1.symm hi

/-- Nor after the disk was asked about it, if it fences. -/
theorem World.Ok.fenced {s : World} (h : s.Ok) :
    ∀ (i : Nat) (p : Place), (s.fence .fencing).places[i]? = some p → p.live = false := by
  intro i p hp
  simp only [World.fence] at hp
  split at hp
  · exact h.last (by decide) i p hp
  · rename_i hn
    cases hv : p.live with
    | false => rfl
    | true =>
      obtain rfl := (h.one i p hp hv).1
      exact absurd ⟨by decide, p, by simpa [List.head?_eq_getElem?] using hp, hv⟩ hn

/-- What the program asks for is decided as the machine decides it. -/
theorem follows_ask {s s' : World} (hok : s.Ok) {a : Ask} {o : Seen}
    (ha : ask .right s a = (some o, s')) :
    ∃ t', s.project.follow o = some t' ∧ Related s' t' := by
  cases a with
  | append n =>
    simp only [ask] at ha
    split at ha <;> simp at ha <;> obtain ⟨rfl, rfl⟩ := ha <;> rename_i hc
    · refine ⟨{ s.project with bytes := s.written + n }, ?_, rfl,
        ⟨hok.one, hok.waiting, hok.before, hok.live⟩⟩
      have : n ≤ 4 - s.written := by omega
      simp [Ideal.follow, decide?, World.project, hc, this]
    · refine ⟨s.project, ?_, rfl, hok⟩
      have : ¬ (s.stage.phase = .writing ∧ 0 < n ∧ n ≤ 4 - s.written) := by
        rw [Stage.writing]
        intro ⟨h, hn, hw⟩
        exact hc ⟨h, hn, by omega⟩
      simp only [Stage.writing] at this
      simp [Ideal.follow, decide?, World.project, this]
  | «seal» =>
    simp only [ask] at ha
    split at ha <;> simp at ha <;> obtain ⟨rfl, rfl⟩ := ha <;> rename_i hc
    · refine ⟨{ s.project with phase := .sealed }, ?_, rfl, hok.rest (by simp) ?_ ?_⟩
      · simp [Ideal.follow, decide?, World.project, hc]
      · exact hok.quiet (by simp [hc.1])
      · exact fun _ => hok.before (.inl hc.1)
    · refine ⟨s.project, ?_, rfl, hok⟩
      simp [Ideal.follow, decide?, World.project, hc]
  | publish =>
    simp only [ask] at ha
    split at ha <;> simp at ha <;> obtain ⟨rfl, rfl⟩ := ha <;> rename_i hc
    · refine ⟨{ s.project with phase := .publishing, asked := s.places.length + 1 }, ?_, rfl, ?_⟩
      · simp [Ideal.follow, decide?, World.project, World.asks, hc]
      · have hq := hok.quiet (by simp [hc])
        exact {
          one := fun i p hp hv => by
            cases i with
            | zero => exact ⟨rfl, .inl rfl⟩
            | succ i => simp [hq i p (by simpa using hp)] at hv
          waiting := fun _ => .inr ⟨.intended, rfl, by decide, by decide, hok.before (.inr hc)⟩
          before := fun h => by simp at h
          live := fun _ _ _ => hok.before (.inr hc) }
    · refine ⟨s.project, ?_, rfl, hok⟩
      have : ¬ s.stage.phase = .sealed := by rwa [Stage.sealed]
      simp [Ideal.follow, decide?, World.project, this]

/-- **The uploader follows its machine**, on a disk that fences. -/
theorem follows : Simulates (uploader .right .fencing) machine Related where
  init s hs := ⟨{}, rfl, by
    subst hs
    exact ⟨rfl, ⟨by simp, by simp, by simp, by simp⟩⟩⟩
  hidden s t s' := by
    rintro ⟨rfl, hok⟩ ⟨a, ha⟩
    cases a with
    | ask a => cases a <;> (simp only [World.act, ask] at ha; repeat' split at ha) <;> simp at ha
    | start i =>
      simp only [World.act] at ha
      split at ha <;> simp at ha
      rename_i hc
      subst ha
      exact ⟨(project_put ..).symm, hok.put hc.2 (by decide) fun _ _ => by decide⟩
    | move i => simp only [World.act] at ha; split at ha <;> simp at ha
    | miss i =>
      simp only [World.act] at ha
      split at ha <;> simp at ha
      rename_i hc
      subst ha
      exact ⟨(project_put ..).symm, hok.put hc.2 (by decide) fun _ _ => by decide⟩
    | answer i =>
      have late : ∀ b p, p.live = false → s.places[i]? = some p →
          answer .right s i b = (none, s') → Related s' s.project := by
        intro b p hp hi h
        simp only [answer, taken] at h
        by_cases hc : i = 0 ∧ s.stage = .waiting
        · simp [hc] at h
        · simp [hc] at h
          subst h
          exact ⟨(project_put ..).symm, hok.put hi (by simp [Place.live])
            fun h0 hw => absurd ⟨h0, hw⟩ hc⟩
      simp only [World.act] at ha
      split at ha
      · rename_i hc
        exact late true .moved (by decide) hc.2 (Option.some.inj ha)
      · simp only [reduceCtorEq, and_false, ↓reduceIte] at ha
        split at ha
        · rename_i hc
          exact late false .missed (by decide) hc.2 (Option.some.inj ha)
        · simp at ha
    | timeout => simp [World.act] at ha
    | look => simp [World.act] at ha
    | leave => simp [World.act] at ha
  seen s t o s' := by
    rintro ⟨rfl, hok⟩ ⟨a, ha⟩
    cases a with
    | ask a =>
      simp only [World.act] at ha
      split at ha <;> simp only [Option.some.injEq, reduceCtorEq] at ha
      exact follows_ask hok ha
    | start i => simp only [World.act] at ha; split at ha <;> simp at ha
    | miss i => simp only [World.act] at ha; split at ha <;> simp at ha
    | move i =>
      simp only [World.act] at ha
      split at ha <;> simp at ha
      rename_i hc
      obtain ⟨_, hp, hs⟩ := hc
      obtain ⟨rfl, hst⟩ := hok.one i _ hp (by decide)
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨{ s.project with stored := true }, ?_, ?_⟩
      · simp [machine, Ideal.follow, World.project, World.number, hs, hst]
      · refine ⟨by simp [World.project, World.put], ?_⟩
        have hl := hok.last (q := .moved) (by decide)
        have h0 : 0 < s.places.length := (List.getElem?_eq_some_iff.mp hp).1
        exact {
          one := fun i p hp' hv => by simp [hl i p hp'] at hv
          waiting := fun _ => .inl ⟨by simp [World.put, h0], rfl⟩
          before := fun hb => by rcases hst with h | h <;> simp [World.put, h] at hb
          live := fun p hp' hv => by simp [hl 0 p hp'] at hv }
    | answer i =>
      have heard : ∀ b p, (p = .moved ∧ b = true ∨ p = .missed ∧ b = false) →
          s.places[i]? = some p → answer .right s i b = (some o, s') →
          ∃ t', s.project.follow o = some t' ∧ Related s' t' := by
        intro b p hpb hp h
        simp only [answer, taken] at h
        by_cases hc : i = 0 ∧ s.stage = .waiting
        · obtain ⟨rfl, hw⟩ := hc
          simp [hw] at h
          obtain ⟨rfl, rfl⟩ := h
          have hb : b = s.stored := by
            rcases hok.waiting hw with ⟨hm, hs⟩ | ⟨q, hm, hq, _, hs⟩ <;> rw [hp] at hm <;>
              obtain rfl := Option.some.inj hm <;> rcases hpb with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
          refine ⟨{ s.project with phase := settled b }, ?_, ?_⟩
          · simp [Ideal.follow, World.project, World.number, hw, hb]
          · refine ⟨by cases b <;> simp [World.project, World.put, over, settled, Stage.phase], ?_⟩
            refine hok.rest (by cases b <;> simp [over]) (hok.last (by decide)) ?_
            cases b <;> simp [over, World.put, ← hb]
        · simp [hc] at h
      simp only [World.act] at ha
      split at ha
      · rename_i hc
        exact heard true .moved (by decide) hc.2 (Option.some.inj ha)
      · simp only [reduceCtorEq, and_false, ↓reduceIte] at ha
        split at ha
        · rename_i hc
          exact heard false .missed (by decide) hc.2 (Option.some.inj ha)
        · simp at ha
    | timeout =>
      simp only [World.act] at ha
      split at ha <;> simp at ha
      rename_i hc
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨{ s.project with phase := .uncertain }, ?_, rfl, ?_⟩
      · simp [machine, Ideal.follow, World.project, World.number, hc.2]
      · exact {
          one := fun i p hp hv => ⟨(hok.one i p hp hv).1, .inr rfl⟩
          waiting := fun h => by simp at h
          before := fun h => by simp at h
          live := hok.live }
    | look =>
      simp only [World.act] at ha
      split at ha <;> simp at ha
      rename_i hc
      obtain ⟨rfl, rfl⟩ := ha
      refine ⟨{ s.project with phase := settled s.stored }, ?_, ?_⟩
      · simp [machine, Ideal.follow, World.project, World.number, hc.2]
      · cases hs : s.stored
        · refine ⟨?_, hok.rest (by simp) hok.fenced fun _ => ?_⟩
          · exact ((project_stage ..).trans (by rw [project_fence]; rfl)).symm
          · have : (s.fence .fencing).stored = s.stored :=
              congrArg Ideal.stored (project_fence s .fencing)
            simp [this, hs]
        · refine ⟨by simp [World.project, settled, Stage.phase, hs], hok.rest (by simp) ?_ (by simp)⟩
          intro i p hp
          simp only [↓reduceIte] at hp
          cases hv : p.live with
          | false => rfl
          | true =>
            have hi := (hok.one i p hp hv).1
            subst hi
            exact absurd hs (hok.live p hp hv)
    | leave =>
      simp only [World.act] at ha
      split at ha <;> simp at ha
      rename_i hc
      obtain ⟨rfl, rfl⟩ := ha
      have h0 : s.removed = 0 := by simpa using hc.2
      refine ⟨{ s.project with over := true }, ?_, ?_, ⟨hok.one, hok.waiting, hok.before, hok.live⟩⟩
      · simp [machine, Ideal.follow, World.project, h0]
      · simp [World.project]

/-! ## What is proved of the machine holds of the uploader -/

theorem decide_bytes {t t' : Ideal} {a : Ask} {commands : List Command}
    (h : decide? t a = some (t', commands)) (hb : t.bytes ≤ 4) : t'.bytes ≤ 4 := by
  cases a <;> simp only [decide?] at h <;> split at h <;> simp at h <;> obtain ⟨rfl, _⟩ := h
  · simp only
    omega
  · exact hb
  · exact hb

/-- `at most four bytes` of `Shop.Rules`, which `flick spec verify --backend
proof` shows of the machine alone. -/
theorem machine_bytes {t t' : Ideal} {os : List Seen} (h : machine.Run t os t')
    (hb : t.bytes ≤ 4) : t'.bytes ≤ 4 := by
  induction h with
  | refl => exact hb
  | @step t o t₁ _ _ hs _ ih =>
    refine ih ?_
    cases o with
    | asked a yes commands =>
      simp only [machine, Ideal.follow] at hs
      split at hs
      · rename_i hd
        split at hs <;> simp at hs
        exact hs ▸ decide_bytes hd hb
      · split at hs <;> simp at hs
        exact hs ▸ hb
    | _ =>
      simp only [machine, Ideal.follow] at hs
      split at hs <;> simp at hs
      subst hs
      exact hb

/-- So it holds of the uploader, whose own rule is another one. -/
theorem uploader_bytes {s : World} {os : List Seen}
    (h : (uploader .right .fencing).Run {} os s) : s.written ≤ 4 := by
  obtain ⟨_, ⟨rfl, _⟩, hb⟩ := follows.always (P := (·.bytes ≤ 4))
    (fun t _ _ ht hr => machine_bytes hr (by rw [show t = {} from ht]; decide)) rfl h
  exact hb

/-! ## Hidden steps come to an end -/

/-- How many hidden steps a rename may still take. -/
def Place.left : Place → Nat
  | .intended => 3
  | .hanging => 2
  | .moved | .missed => 1
  | .answered => 0

def World.left (s : World) : Nat := (s.places.map Place.left).sum

theorem left_set {ps : List Place} {i : Nat} {p q : Place} (h : ps[i]? = some p)
    (hq : q.left < p.left) : ((ps.set i q).map Place.left).sum < (ps.map Place.left).sum := by
  induction ps generalizing i with
  | nil => simp at h
  | cons r ps ih =>
    cases i with
    | zero =>
      obtain rfl : r = p := by simpa using h
      simpa using hq
    | succ i => simpa using ih (by simpa using h)

/-- Each hidden step of the uploader is one of the few that a rename has. -/
theorem measured (d : Disk) : (uploader .right d).Measured World.left := by
  rintro s s' ⟨a, ha⟩
  cases a with
  | ask a => cases a <;> (simp only [World.act, ask] at ha; repeat' split at ha) <;> simp at ha
  | start i =>
    simp only [World.act] at ha
    split at ha <;> simp at ha
    rename_i hc
    exact ha ▸ left_set hc.2 (by decide)
  | move i => simp only [World.act] at ha; split at ha <;> simp at ha
  | miss i =>
    simp only [World.act] at ha
    split at ha <;> simp at ha
    rename_i hc
    exact ha ▸ left_set hc.2 (by decide)
  | answer i =>
    have rest : ∀ b p, 0 < p.left → s.places[i]? = some p →
        answer .right s i b = (none, s') → s'.left < s.left := by
      intro b p hp hi h
      simp only [answer] at h
      split at h <;> simp at h
      exact h ▸ left_set hi hp
    simp only [World.act] at ha
    split at ha
    · rename_i hc
      exact rest true .moved (by decide) hc.2 (Option.some.inj ha)
    · split at ha
      · rename_i hc
        exact rest true .hanging (by decide) hc.2.1 (Option.some.inj ha)
      · split at ha
        · rename_i hc
          exact rest false .missed (by decide) hc.2 (Option.some.inj ha)
        · simp at ha
  | timeout => simp [World.act] at ha
  | look => simp [World.act] at ha
  | leave => simp [World.act] at ha

/-- **The uploader shows something again and again** in a run that goes on. -/
theorem goes {d : Disk} {s : Nat → World} {l : Nat → Option Seen}
    (hr : (uploader .right d).Forever s l) : Goes l :=
  seen_again (measured d) hr

/-- Where the machine may give up on a rename, so may the uploader, and the
same with a look for the file. So the fairness that the machine asks of the
two is what the program owes its timer and its disk. -/
theorem may_give_up {s : World} {t : Ideal} (h : Related s t) (ho : t.over = false)
    (ht : t.phase = .publishing) :
    ∃ s', (uploader .right .fencing).step s (some (.gaveUp t.asked)) s' := by
  obtain ⟨rfl, _⟩ := h
  have h0 : s.removed = 0 := by simpa [World.project] using ho
  exact ⟨_, .timeout, by simp [World.act, h0, Stage.publishing.mp ht, World.number, World.project]; rfl⟩

theorem may_look {s : World} {t : Ideal} (h : Related s t) (ho : t.over = false)
    (ht : t.phase = .uncertain) :
    ∃ s', (uploader .right .fencing).step s (some (.found t.asked t.stored)) s' := by
  obtain ⟨rfl, _⟩ := h
  have h0 : s.removed = 0 := by simpa [World.project] using ho
  exact ⟨_, .look, by simp [World.act, h0, Stage.uncertain.mp ht, World.number, World.project]; rfl⟩

end Flick.Simulation.Upload
