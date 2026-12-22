import PaperAlignment.BlockEndpoints
import PaperAlignment.BlockTrust

/-! Section 13, Lemma blocklem. All probability estimates are consequences
of the construction, including the control of activations. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {β : ℝ}
open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
open Method Method.Vary Alarm.OffBall Alarm.OffBall.Source Method.MeanPath Reset

/-- The strip and mass bounds can be prescribed independently. The operator
constant is independent of the requested power and all the cells. -/
theorem paper_blocklem (Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L : ℝ) (hl : 0 ≤ L+1)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
    q.δ ≤ β → ∀ A J : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, β < b → b ≤ 1 →
    ∀ p : ℕ, ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m, a.N = N →
      AdmissibleRecord Wn φ q m L B J a → withinCap a P (A*a.i.variance) a.r.k →
        BlockTail P a (Real.exp (-b*N)) C p := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [OffBall.clipping Wn φ (by norm_num : (0:ℝ) ≤ 64),
    eventually_gt_atTop (0:ℝ)] with B hc hb
  intro q m d hh hδ A J
  obtain ⟨l,hsc,ht⟩ := ((all_scarce Wn φ m L hl d hh hb hc hδ hu hT).and
    (paper_preceding Wn φ m L hl d hh hb hδ hu)).exists
  obtain ⟨J',hA,hJ⟩ := ((Vary.large_height φ (rateAt l) q.beta (A/4)).and
    (eventually_ge_atTop J)).exists
  have hA' : A ≤ (rateAt l).height φ β J' := by linarith only [hA]
  obtain ⟨C,hC,hb'⟩ := (hsc J').paper_chain
  refine ⟨C,hC,?_⟩
  intro b hβ h₁ p
  filter_upwards [hb' p,ht J',Mesh.short_top hβ,eventually_ge_atTop (1:ℝ)]
    with N hb' ht htop hn
  intro a he ha hcap
  subst N
  have ha' := mass_mono ha hJ
  have hpre : BeforeCap P ((rateAt l).height φ β J') a := by
    intro i hi _ t h
    exact (hcap i hi t h).trans_le (mul_le_mul_of_nonneg_right hA' a.i.variance_pos.le)
  obtain ⟨hm,k,hk⟩ := paper_ladder ha hn h₁ htop
  have hp : Preceding a P ((rateAt l).height φ β J') :=
    ⟨(Nat.zero_le k).trans_lt hk.level, ht a (scales ha).1.symm ha' hpre,hpre⟩
  have hw : Real.exp (-a.N) ≤ Real.exp (-b*a.N) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h₁ (zero_le_one.trans hn)])
  obtain ⟨Y,E,hE,hp',κ,K,z,hz,hcells⟩ := hb' rfl ha' hp hk hm hw
  exact ⟨k,hk,_,_,hz.two_inverses,E,hE,hp',fun z hu => (hcells z hu).2⟩

#print axioms paper_blocklem
end Critical.Shield.Spatial
