import Critical.TransitBalanceNorm

noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass
open scoped FixedMass InnerProductSpace
local instance transitBalanceLastInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}


def endCharge (s : Setup β) (κ : ℝ) :=
  1+4*doseBill (10*s.δ) κ (4*s.M)/(10*s.δ)^2

theorem Course.Born.last_change (h : p.Born W φ L B c) (hk : Slope (10*q.setup.δ) κ)
    (hj : j < p.r.k) (hπ : 2*Real.pi*crossRadius p.r j ≤ 1) {E : ℝ} (he : 0 < E)
    (ha : ∀ l, (supply P).real (p.site j l).event ≤ E^2) :
    |(∫ z, p.normAt (j+1) (p.r.t (j+1)) z ∂supply P) -
      ∫ z, p.normAt j (p.r.t (j+1)) z ∂supply P| ≤ endCharge q.setup κ * E := by
  obtain ⟨N,i,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ := h
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  let y := original W φ i B c d
  let u := m.data W φ i r j
  let p := physical W φ m L B N i c x hG hn r
  let f := m.rule W r a ⌊i.length⌋₊
  let sq := LastPair.normSq (i := i) (m := m) (hG := hG) (r := r) (j := j) W φ
  have hd (l : ℕ) : (p.pre l).ref = d := f.principal r hn y l
  obtain ⟨b⟩ := charge_terminal i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj hk hπ
  have eq (z) : p.normAt (j+1) (p.r.t (j+1)) z = sq b.post z ∧
      p.normAt j (p.r.t (j+1)) z = sq b.pre z := by
    have h₀ : (b.pre (u z)).U =
        (m.prior W r a hn y j).V z := by
      rw [b.before]
      unfold u
      suffices hh : ∀ l ≤ j, (m.startAt i r B c d a hn j l).V (m.data W φ i r j z) =
          (m.prior W r a hn y l).V z from hh j le_rfl
      rintro (_|l) hl
      · rfl
      · exact m.same_potential W φ i r B c d a hn j z l (Nat.le_of_succ_le hl)
          (fun _ => true)
    have h₄ : (b.post (u z)).U =
        (m.prior W r a hn y (j+1)).V z := by
      rw [b.after]
      exact m.same_potential W φ i r B c d a hn j z j le_rfl (fun _ => true)
    have hw : (crossRadius r j)^2 = p.r.t (j+1) := Real.sq_sqrt (r.pos _).le
    rw [← hw]
    have ht : 0 < (crossRadius r j)^2 := hw.symm ▸ p.r.pos _
    exact ⟨Course.normAt_state (p := p) (b.post (u z)) ht (hG := hG) rfl rfl (hd _) h₄,
      Course.normAt_state (p := p) (b.pre (u z)) ht (hG := hG) rfl rfl (hd _) h₀⟩
  have hs : Integrable (sq b.post) (supply P) :=
    LastPair.integrable_normSq W φ m (m.startAt i r B c d a hn j (j+1)) b.post hj
      (m.base_ref i r B c d a hn j _) b.after
  have hs' : Integrable (sq b.pre) (supply P) :=
    LastPair.integrable_normSq W φ m (m.startAt i r B c d a hn j j) b.pre hj
      (m.base_ref i r B c d a hn j _) b.before
  change |(∫ z, p.normAt (j+1) (p.r.t (j+1)) z ∂supply P) -
      ∫ z, p.normAt j (p.r.t (j+1)) z ∂supply P| ≤ _
  simp_rw [fun z => (eq z).1,fun z => (eq z).2]
  rw [← integral_sub hs hs']
  exact b.price W φ he (fun k =>
    (measureReal_mono (m.alarms W r a hn y j k)).trans (ha k))

open OffBall.Source

theorem last_change (ho : v.p.Origin W φ L B) (hk : Slope (10*q.setup.δ) κ)
    (hj : v.j+1 = v.p.r.k) (hπ : 2*Real.pi*crossRadius v.p.r v.j ≤ 1)
    (hh : v.p.safe (law P : Measure (Space Ω)) v.j) :
    |v.p.massFactor P - Mark.zeroMode v 0| ≤
      endCharge q.setup κ * Real.exp (-(β/4)*v.p.i.length) := by
  have hprice (u) : (supply P).real (v.p.site v.j u).event ≤
      Real.exp (-(β/4)*v.p.i.length)^2 := by
    refine (hh u).trans ?_
    change Seed.deviation (v.p.site v.j u).i (v.p.site v.j u).x (v.p.site v.j u).τ
      ((v.p.site v.j u).r.t ((v.p.site v.j u).j + 1)) ≤ _
    rw [← (v.p.site v.j u).price,← Real.exp_nat_mul]
    have hl : β/3 ≤ (v.p.site v.j u).margin := (ho.regular.margin _ v.inside).1
    have ht : -(rate (v.p.site v.j u).margin) ≤ -(β/2) := by
      unfold rate
      linarith only [hl,q.beta]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right ht v.p.i.length_pos.le).trans_eq
      (by push_cast; ring))
  obtain ⟨_,h⟩ := ho.born
  rw [← Course.normAt_final,← Mark.normAt_end ho,Course.finalTime,← hj]
  exact h.last_change hk v.inside hπ (Real.exp_pos _) hprice

end Critical.Shield.Alarm

