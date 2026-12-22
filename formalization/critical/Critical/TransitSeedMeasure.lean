import Critical.TransitSeedTimes
import Critical.ScalarEvolution
import Critical.ResetBudget

noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes Readout Filter Set
open scoped FixedMass
local instance transitSeedMeasureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

open Critical.Budget
namespace View
variable {β N Z : ℝ} (q : Plan β)


variable {q} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {L B x τ : ℝ} {n : ℕ} {p : Record.Point N L}
  {r : Mesh q.setup N τ}
  {hn : 0 < (n:ℝ)} {f : Paint (Ω × ℝ)}

structure Tested (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B Z : ℝ) (p : Record.Point N L)
    (r : Mesh q.setup N τ) (hn : 0 < (n:ℝ))
    (f : Paint (Ω × ℝ)) (x : ℝ) : Prop where
  charges : Charges q N Z
  ready : Ready φ W q L B N p.i
  tape : Opening φ W q (L+1) B N p.i n τ
  parameters : Record.Parameters φ W p (2*β) (tau a)
  principal : Principal p.kinetic
  clock : |x| ≤ 2*β/1000
  early : Subtests (normalProduct P : Measure (Ω × ℝ)) q p.i x
    (Seed.sample φ W B p.i p.c p.kinetic) (Readout.reference p) r hn f (cut r) (2*β)

namespace Tested
variable (h : Tested W φ q B Z p r hn f x)

include h in
theorem parameters' : Record.Parameters φ W p (2*β) (rate N Z/2) := by
  have he : rate N Z/2 ≤ tau a := by linarith only [h.charges.rate_bound,h.charges.rate_pos]
  obtain ⟨hl,hu,hm,hg,hg',hp⟩ := h.parameters
  exact ⟨hl,by linarith only [hu,he],hm,hg,hg',hp.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg he) (zero_le_one.trans hl)))⟩

def band : Record.Band φ W N (D q) (rate N Z) (rate N Z/2) where
  L := L
  p := p
  C := cap q
  β := 2*β
  layers := h.early.layers h.tape (h.tape.potential h.ready.2) h.principal (point_mass p.size.length p.mass)
    h.clock _ (Seed.physical φ W p) h.charges.ready
  hC := large q
  hβ := h.charges.ready.1
  ha := half_pos h.charges.rate_pos
  ha' := by
    have hh := h.charges.rate_bound
    unfold tau a at hh
    linarith only [hh]
  hξ := h.charges.room
  hB := ⟨le_max_left _ _,le_max_right _ _⟩
  param := h.parameters'

def observation : h.band.Observation where
  m := index r Z
  s := a*Z
  J := p.G
  cube := matrixCube_of_upper p.symm p.cube
  rate := le_rfl
  log := h.charges.log
  radius := by
    rw [rate_eq h.charges.positive]
    unfold tau a
    linarith only [h.charges.pos]
  distance :=
    let ht := View.radius r h.charges h.tape
    h.early.distance h.tape (h.tape.potential h.ready.2) h.principal (point_mass p.size.length p.mass)
      h.clock _ (Seed.physical φ W p) h.charges.ready
      (Real.exp_pos _) h.charges.damp.1 h.charges.damp.2
      (show β ≤ a/4 by unfold a; linarith only [h.charges.tiny])
      ht.1 ht.2.2.2 h.charges.small
  atScale := by
    intro ω
    let l := f.flow r hn
    let b := Seed.sample φ W B p.i p.c p.kinetic
    refine ⟨l.prefixRun b ω h.principal
      (h.tape.clipped (point_mass p.size.length p.mass) p.kinetic ω)
      h.tape.good (h.early.boxes ω) h.early.stop h.early.bound,rfl,?_⟩
    change layerTime (l.layer b) τ (index r Z) ≤
        RealAxis.HeatSymbol.time (a*Z) ∧
      RealAxis.HeatSymbol.time (a*Z) ≤
        (1+10*q.δ/2)*layerTime (l.layer b) τ (index r Z)
    rw [l.time]
    have ht := View.radius r h.charges h.tape
    exact ⟨ht.2.1,ht.2.2.1⟩

def anchor : RealAxis.Anchor φ W :=
  ⟨N,D q,rate N Z,rate N Z/2,h.band,h.observation⟩

theorem law : h.anchor.law = p.law φ W := rfl

theorem sized {C α : ℝ} (hc : D q ≤ C) (ha : 10*α ≤ tau a) :
    h.anchor.sized Z C α := by
  change D q ≤ C ∧ 10*α*Z ≤ rate N Z*N ∧ rate N Z*N ≤ Z
  rw [rate_eq h.charges.positive]
  exact ⟨hc,mul_le_mul_of_nonneg_right ha h.charges.pos.le,
    mul_le_of_le_one_left h.charges.pos.le (by norm_num [tau,a])⟩

end Tested
end View
end Critical.Seed
