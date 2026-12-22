import Critical.JointOffLocal

/-! Failure of the conditional bound has a witness in the sigma-algebra
of the restricted earlier data. No measurable choice of an activating
site or of a minimizer of a Rayleigh quotient is used. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 95000

variable {β N L B : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop}

def Shrink (v : Visit (law P : Measure (Space Ω)) scope) (A : Set (Space Ω)) (κ : ℝ) :=
  ∃ l < v.j, ∃ (y : UnitTorus) (R : ℝ), 0 < R ∧
    R + m.padding φ v.p.i v.p.r l ≤ κ*v.radius ∧
    m.localized W φ v.p.i v.p.r l (testing R y) A

def Trial (v : Visit (law P : Measure (Space Ω)) scope) (A : Set (Space Ω)) (κ γ H : ℝ) :=
  v.Trusted ∧ Shrink W φ v A κ ∧
  Real.exp (-H*v.p.i.length) ≤ (supply P).real A ∧
  Real.exp (-γ*v.p.i.length)*(supply P).real A ≤ (supply P).real (A ∩ v.site.relaxed)

theorem failed {i : Cutoff} {b : Mesh q.setup N (micro L B i)}
    {hn : 0 < (⌊i.length⌋₊:ℝ)} {G : KineticMatrix} {hG : matrixCube G (1/8)}
    {c x κ γ H : ℝ} (hp : scope (physical W φ m L B N i c x hG hn b))
    (ht : ∀ j < b.k, (physical W φ m L B N i c x hG hn b).trusted
      (law P : Measure (Space Ω)) j)
    (hs : ¬ m.SmallInput W φ i b hn hG c κ γ H) :
    ∃ (v : Visit (law P : Measure (Space Ω)) scope) (A : Set (Space Ω)),
      v.p.i = i ∧ Trial W φ v A κ γ H := by
  by_contra hf
  apply hs
  intro j hj p l hl y R hr hk
  let v : Visit (law P : Measure (Space Ω)) scope :=
    ⟨physical W φ m L B N i c x hG hn b,hp,j,hj,p,fun k h => (ht k (h.trans hj)).safe⟩
  have hd := regional_le W φ m i b l y R
  refine ⟨_,hd,regional_sees W φ m i b l y R,?_⟩
  intro E hE he
  refine le_of_not_gt fun ha => ?_
  have h := conditional (μ := supply P) (a := Real.exp (-γ*i.length)) hd hE
  exact hf ⟨v,_,rfl,fun k h => ht k (h.trans hj),⟨l,hl,y,R,hr,hk,h.1⟩,ha.le,
    h.2.trans (measureReal_mono (Set.inter_subset_inter_right _ he))⟩

end Critical.Shield.Alarm.OffBall

