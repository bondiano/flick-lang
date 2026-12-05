import Formal.Bytecode.Sim.Tokens

/-!
# Where the translation of a block suffix sits in the code

`CodeAt p code pc ins ex T next site` says that `code`, from program counter
`pc` on, starts with the translation of the instructions `ins` and the exit
`ex` under tokens `T`, next free slot `next` and record-read site `site`. A
running memory frame at `atIdx` of its block and the bytecode frame at `pc`
are related through it with `ins := block.instrs.drop atIdx`. The lemmas below
read off the instruction at `pc` and the `CodeAt` of what follows it.
-/

namespace Flick.Bytecode

open Flick.MemoryMachine

def CodeAt (p : Program) (code : List BInstr) (pc : Nat) (ins : List Instr) (ex : BlockExit)
    (T : Tokens) (next site : Nat) : Prop :=
  ∃ seg n s, transBlock p (.mk ins ex) T next site pc = .ok (seg, n, s) ∧ seg <+: code.drop pc

theorem prefix_cons_drop {code : List BInstr} {pc : Nat} {i : BInstr} {seg : List BInstr}
    (h : (i :: seg) <+: code.drop pc) : code[pc]? = some i ∧ seg <+: code.drop (pc + 1) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨?_, ?_⟩
  · have := congrArg (·[0]?) ht
    simp only [List.cons_append, List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
    exact this.symm
  · refine ⟨t, ?_⟩
    have := congrArg List.tail ht
    simpa [List.tail_drop] using this

theorem prefix_append_drop {code : List BInstr} {pc : Nat} {a b : List BInstr}
    (h : (a ++ b) <+: code.drop pc) : b <+: code.drop (pc + a.length) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  have := congrArg (List.drop a.length) ht
  simp only [List.append_assoc, List.drop_left, List.drop_drop] at this
  exact this

theorem transInstrs_mono {p : Program} :
    ∀ {ins : List Instr} {T T' : Tokens} {next site n s' : Nat} {is : List BInstr},
      transInstrs p ins T next site = .ok (is, T', n, s') → next ≤ n
  | [], _, _, _, _, _, _, _, h => by
      simp only [transInstrs, Except.ok.injEq, Prod.mk.injEq] at h; omega
  | .let_ b op :: rest, T, T', next, site, n, s', is, h => by
      simp only [transInstrs, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨_, -, ⟨is', T2, n2, s2⟩, h2, h⟩ := h
      simp only [Prod.mk.injEq] at h
      have := transInstrs_mono h2; omega
  | .dup l :: rest, T, T', next, site, n, s', is, h => by
      simp only [transInstrs, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨_, -, ⟨is', T2, n2, s2⟩, h2, h⟩ := h
      simp only [Prod.mk.injEq] at h
      have := transInstrs_mono h2; omega
  | .drop l :: rest, T, T', next, site, n, s', is, h => by
      simp only [transInstrs, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
      obtain ⟨_, -, ⟨is', T2, n2, s2⟩, h2, h⟩ := h
      simp only [Prod.mk.injEq] at h
      have := transInstrs_mono h2; omega

mutual
  theorem transBlock_mono {p : Program} :
      ∀ (blk : Block) {T : Tokens} {next site base n s' : Nat} {code : List BInstr},
        transBlock p blk T next site base = .ok (code, n, s') → next ≤ n
    | .mk ins ex, T, next, site, base, n, s', code, h => by
        simp only [transBlock, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨⟨is, T2, n2, s2⟩, h1, ⟨es, n3, s3⟩, h2, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have h4 := transInstrs_mono h1
        have h5 := transExit_mono ex h2
        exact Nat.le_trans h4 h5

  theorem transExit_mono {p : Program} :
      ∀ (ex : BlockExit) {T : Tokens} {next site base n s' : Nat} {code : List BInstr},
        transExit p ex T next site base = .ok (code, n, s') → next ≤ n
    | .ret l, T, next, site, base, n, s', code, h => by
        simp only [transExit, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨_, -, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        omega
    | .branch c tb eb, T, next, site, base, n, s', code, h => by
        simp only [transExit, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at h
        obtain ⟨⟨cs, T1⟩, -, ⟨tc, n1, s1⟩, h1, ⟨ec, n2, s2⟩, h2, h⟩ := h
        simp only [Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h
        have h4 := transBlock_mono tb h1
        have h5 := transBlock_mono eb h2
        exact Nat.le_trans h4 h5
end

/-- The code after a `let`. -/
theorem CodeAt.let_ {p : Program} {code : List BInstr} {pc : Nat} {b : Local} {op : MemOp}
    {rest : List Instr} {ex : BlockExit} {T : Tokens} {next site : Nat}
    (h : CodeAt p code pc (.let_ b op :: rest) ex T next site) :
    ∃ bi T1 site1, transOp p op next T site = .ok (bi, T1, site1) ∧ code[pc]? = some bi ∧
      CodeAt p code (pc + 1) rest ex ((b, next) :: T1) (next + 1) site1 := by
  obtain ⟨seg, n, s, ht, hp⟩ := h
  simp only [transBlock, transInstrs, bind_eq_ok] at ht
  obtain ⟨⟨is, T2, n2, s2⟩, h1, h2⟩ := ht
  obtain ⟨⟨bi, T1, site1⟩, hop, h1⟩ := h1
  obtain ⟨⟨is', T3, n3, s3⟩, hrest, h1⟩ := h1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
  obtain ⟨⟨es, n4, s4⟩, hex, h2⟩ := h2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  obtain ⟨hpc, hp'⟩ := prefix_cons_drop (by simpa using hp)
  refine ⟨bi, T1, site1, hop, hpc, is' ++ es, n4, s4, ?_, hp'⟩
  simp only [transBlock, bind_eq_ok]
  refine ⟨(is', T3, n3, s3), hrest, (es, n4, s4), ?_, rfl⟩
  simpa [Nat.add_assoc, Nat.add_comm 1] using hex

/-- The code after a `dup`. -/
theorem CodeAt.dup {p : Program} {code : List BInstr} {pc : Nat} {l : Local}
    {rest : List Instr} {ex : BlockExit} {T : Tokens} {next site : Nat}
    (h : CodeAt p code pc (.dup l :: rest) ex T next site) :
    ∃ s, peekTok T l = .ok s ∧ code[pc]? = some (.dup s next) ∧
      CodeAt p code (pc + 1) rest ex ((l, next) :: T) (next + 1) site := by
  obtain ⟨seg, n, s', ht, hp⟩ := h
  simp only [transBlock, transInstrs, bind_eq_ok] at ht
  obtain ⟨⟨is, T2, n2, s2⟩, h1, h2⟩ := ht
  obtain ⟨src, hpeek, h1⟩ := h1
  obtain ⟨⟨is', T3, n3, s3⟩, hrest, h1⟩ := h1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
  obtain ⟨⟨es, n4, s4⟩, hex, h2⟩ := h2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  obtain ⟨hpc, hp'⟩ := prefix_cons_drop (by simpa using hp)
  refine ⟨src, hpeek, hpc, is' ++ es, n4, s4, ?_, hp'⟩
  simp only [transBlock, bind_eq_ok]
  refine ⟨(is', T3, n3, s3), hrest, (es, n4, s4), ?_, rfl⟩
  simpa [Nat.add_assoc, Nat.add_comm 1] using hex

/-- The code after a `drop`. -/
theorem CodeAt.drop {p : Program} {code : List BInstr} {pc : Nat} {l : Local}
    {rest : List Instr} {ex : BlockExit} {T : Tokens} {next site : Nat}
    (h : CodeAt p code pc (.drop l :: rest) ex T next site) :
    ∃ s T1, takeTok T l = .ok (s, T1) ∧ code[pc]? = some (.drop s) ∧
      CodeAt p code (pc + 1) rest ex T1 next site := by
  obtain ⟨seg, n, s', ht, hp⟩ := h
  simp only [transBlock, transInstrs, bind_eq_ok] at ht
  obtain ⟨⟨is, T2, n2, s2⟩, h1, h2⟩ := ht
  obtain ⟨⟨src, T1⟩, htake, h1⟩ := h1
  obtain ⟨⟨is', T3, n3, s3⟩, hrest, h1⟩ := h1
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
  obtain ⟨⟨es, n4, s4⟩, hex, h2⟩ := h2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl, rfl⟩ := h2
  obtain ⟨hpc, hp'⟩ := prefix_cons_drop (by simpa using hp)
  refine ⟨src, T1, htake, hpc, is' ++ es, n4, s4, ?_, hp'⟩
  simp only [transBlock, bind_eq_ok]
  refine ⟨(is', T3, n3, s3), hrest, (es, n4, s4), ?_, rfl⟩
  simpa [Nat.add_assoc, Nat.add_comm 1] using hex

/-- The code of a `Return` exit. -/
theorem CodeAt.ret {p : Program} {code : List BInstr} {pc : Nat} {l : Local}
    {T : Tokens} {next site : Nat} (h : CodeAt p code pc [] (.ret l) T next site) :
    ∃ s T1, takeTok T l = .ok (s, T1) ∧ code[pc]? = some (.ret s) := by
  obtain ⟨seg, n, s', ht, hp⟩ := h
  simp only [transBlock, transInstrs, transExit, bind_eq_ok, pure, Except.pure,
    Except.ok.injEq] at ht
  obtain ⟨_, rfl, _, ⟨⟨src, T1⟩, htake, rfl⟩, h2⟩ := ht
  simp only [Prod.mk.injEq, List.nil_append] at h2 htake
  obtain ⟨rfl, -, -⟩ := h2
  exact ⟨src, T1, htake, (prefix_cons_drop hp).1⟩

theorem Block.eta (b : Block) : Block.mk b.instrs b.exit = b := by cases b; rfl

/-- The code of a `Branch` exit and of both its blocks. -/
theorem CodeAt.branch {p : Program} {code : List BInstr} {pc : Nat} {c : Local}
    {tb eb : Block} {T : Tokens} {next site : Nat}
    (h : CodeAt p code pc [] (.branch c tb eb) T next site) :
    ∃ cs T1 elsePc next1 site1, takeTok T c = .ok (cs, T1) ∧
      code[pc]? = some (.branch cs (pc + 1) elsePc) ∧
      CodeAt p code (pc + 1) tb.instrs tb.exit T1 next site ∧
      CodeAt p code elsePc eb.instrs eb.exit T1 next1 site1 ∧ next ≤ next1 := by
  obtain ⟨seg, n, s', ht, hp⟩ := h
  simp only [transBlock, transInstrs, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ht
  obtain ⟨_, rfl, ⟨es, n2, s2⟩, hex, hseg⟩ := ht
  simp only [Prod.mk.injEq] at hseg
  obtain ⟨rfl, rfl, rfl⟩ := hseg
  simp only [transExit, bind_eq_ok, pure, Except.pure, Except.ok.injEq] at hex
  obtain ⟨⟨cs, T1⟩, htake, ⟨tc, n3, s3⟩, htb, ⟨ec, n4, s4⟩, heb, hes⟩ := hex
  simp only [Prod.mk.injEq] at hes
  obtain ⟨rfl, rfl, rfl⟩ := hes
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hp ⊢
  obtain ⟨hpc, hp'⟩ := prefix_cons_drop hp
  refine ⟨cs, T1, pc + 1 + tc.length, n3, s3, htake, hpc, ⟨tc, n3, s3, ?_, ?_⟩,
    ⟨ec, n4, s4, ?_, ?_⟩, transBlock_mono _ htb⟩
  · rw [Block.eta]; exact htb
  · exact (List.prefix_append tc ec).trans hp'
  · rw [Block.eta]; exact heb
  · exact prefix_append_drop hp'

end Flick.Bytecode
