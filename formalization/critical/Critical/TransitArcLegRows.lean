import Critical.TransitArcLegLocal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegRowsSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

theorem noise_of_rows (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (ha : 0 ≤ A) (hd : 0 < D)
    (Y : Fin b.n → Fin b.n → (ℕ → Ω) → E₀)
    (h : ∀ i j, LocalVector W b i j (Y i j) A D κ)
    (hs : ∀ i z, slice b i (F z) = ∑ j, Y i j z) :
    NoiseLeg W b F (packing κ*(2*A)) D (κ/8) := by
  have hc := packing_nonneg κ
  refine ⟨by positivity,?_,?_⟩
  · intro i
    simp_rw [hs]
    refine sum_of_bounds hw hu hk (by positivity) i (fun j => (h i j).measured) ?_
    intro j
    refine (h i j).size.mono (mul_le_mul (by linarith only [ha] : A ≤ 2*A)
      (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
    have he := mul_nonneg hk.le (div_nonneg
      (dist_nonneg (x:=b.center i) (y:=b.center j)) hw.le)
    linarith only [he]
  intro i R hR
  have hr := le_trans (mul_pos hd hw).le hR
  choose U hm hU he using fun j => (h i j).close hw hk ha hr hR
  have hm' (j) : Measurable (U j) := (hm j).mono (rawInfo W
    (Metric.closedBall (b.center i) (R/4))).le le_rfl
  refine ⟨fun z => ∑ j, U j z,Finset.measurable_sum _ fun j _ => hm j,
    sum_of_bounds hw hu hk (by positivity) i hm' hU,?_⟩
  have h₀ : (fun z => slice b i (F z)) - (fun z => ∑ j, U j z) =
      fun z => ∑ j, (Y i j-U j) z := by
    funext z
    simp only [Pi.sub_apply,hs,Finset.sum_sub_distrib]
  rw [h₀,mul_assoc (packing κ)]
  refine sum_of_bounds hw hu hk ?_ i (fun j => (h i j).measured.sub (hm' j)) he
  unfold clusterTail
  positivity

end Critical.LinearFlow.Meter
