import Critical.AlarmMaskComm

/-! Compact tests are pulled back, smoothed and optionally adjusted
in the earlier medium. Compose this single family with each physical
half mask to obtain all factors in the weak limit argument. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Sparse
variable (b : Sparse W v z)

theorem half_zero (i : ℕ) {u : ℕ × ℕ → UnitTorusL2}
    (hu : Tendsto u rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p => (v p.2).half W (b.regular p.2) (z p.2) i (u p))
      rareIteratedLimit (𝓝 0) := by
  let C := Real.sqrt q.setup.M / (shrink q*shrink q^i)
  have he := hu.norm.const_mul C
  rw [norm_zero,mul_zero] at he
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun p => ?_) he)
  exact ((v p.2).half W (b.regular p.2) (z p.2) i).le_of_opNorm_le
    ((v p.2).half_norm _ _ _) _

theorem commute (i : ℕ) (c : Lens) {u : ℕ × ℕ → UnitTorusL2} {C : ℝ}
    (hu : ∀ᶠ p in rareIteratedLimit, ‖u p‖ ≤ C) :
    Tendsto (fun p =>
      (v p.2).half W (b.regular p.2) (z p.2) i ((v p.2).localizer c (u p)) -
      (v p.2).localizer c ((v p.2).half W (b.regular p.2) (z p.2) i (u p)))
      rareIteratedLimit (𝓝 0) := by
  have hn : Tendsto (fun p : ℕ × ℕ => (⌊(v p.2).p.i.length⌋₊:ℝ)) rareIteratedLimit atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
      (b.large.comp iterated_second))
  have he := (tendsto_const_nhds (x := Real.sqrt q.setup.M*c.slope*(4*Real.exp 2))
    |>.div_atTop hn).mul_const C
  rw [zero_mul] at he
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) (hu.mono fun p hp => ?_) he)
  have hc := c.slope_pos
  exact ((v p.2).comm _ _ _ _ _).trans (mul_le_mul_of_nonneg_left hp (by positivity))

end Sparse

namespace Series
variable (x : Series v z) (d : ℕ) (a : TestingScale (windows v z)) (raw : Bool)

def action (p : ℕ × ℕ) : UnitTorusOperator :=
  let r := (x.track p.2).medium (d+p.1)
  if raw then 1 else 1-r.step.R*r.U

def distorted (p : ℕ × ℕ) : Beam :=
  ((x.action d raw p * a.S p).restrictScalars ℝ) ∘L (windows v z p.2).view.adjoint

theorem distorted_test (k : RareWeakPDETest) (p : ℕ × ℕ) :
    x.distorted d a raw p k.asLp = x.moved d a raw k p := by
  cases raw <;> rfl

structure Mobile where
  K : ℝ
  nonneg : 0 ≤ K
  size : ∀ᶠ p in rareIteratedLimit, ‖x.distorted d a raw p‖ ≤ K
  cuts : ∀ (c : Lens) k, Tendsto (fun p => x.distorted d a raw p (c.act k) -
    (v p.2).localizer c (x.distorted d a raw p k)) rareIteratedLimit (𝓝 0)

variable {x d a raw}

def Mobile.factors (r : x.Mobile d a raw) (b : Sparse W v z) : Factors b d where
  V i p := (((v p.2).half W (b.regular p.2) (z p.2) (d+i)).restrictScalars ℝ) ∘L
    x.distorted d a raw p
  K := Real.sqrt q.setup.M * r.K
  pos := mul_nonneg (Real.sqrt_nonneg _) r.nonneg
  size := by
    intro i
    have ha := shrink_pos q
    filter_upwards [r.size] with p hp
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) r.nonneg) (by positivity))
    intro k
    refine (((v p.2).half W (b.regular p.2) (z p.2) (d+i)).le_of_opNorm_le
      ((v p.2).half_norm _ _ _) _).trans ?_
    exact (mul_le_mul_of_nonneg_left
      ((x.distorted d a raw p).le_of_opNorm_le hp k) (by positivity)).trans_eq (by ring)
  cut := by
    intro i c
    refine ⟨fun p => (v p.2).localizer c,fun p => (v p.2).localizer_symmetric c,?_,
      fun k => .of_forall fun p => (v p.2).detect _ _ _ _ _⟩
    intro k
    have ht := (b.half_zero (d+i) (r.cuts c k)).add
      (b.commute (d+i) c (r.size.mono fun p hp => (x.distorted d a raw p).le_of_opNorm_le hp k))
    simp only [map_sub,sub_add_sub_cancel,zero_add] at ht
    exact ht

end Series
end Critical.Shield.Alarm
