import Critical.TangentThirdMoments

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicLeadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicLeadingTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Tangent.Cubic (avg)
local notation "e" => torusOperatorMode 1
variable {W} {Z U V : Ω → ℂ}

variable {s : ℝ} {a₁ a₂ : I → ℝ} {F G : Ω → Op} {j k : I}
local notation "τ₃" => Tangent.Cubic.triple

variable {m : I → ℂ} {K : Op} {T : Ω → Op}

def WickSlot (P : ProbabilityMeasure Ω) (K : Op) (F T : Ω → Op)
    (i j k l r v : I) :=
  τ₃ (P : Measure Ω) (note F k l) (note F r v) (bridge T F K i j) +
  τ₃ (P : Measure Ω) (note F k l) (note F r v) (bridge F T K i j) +
  τ₃ (P : Measure Ω) (note T i j) (note F r v) (bridge F F K k l) +
  τ₃ (P : Measure Ω) (note T i j) (note F k l) (bridge F F K r v)

def WickLeading (P : ProbabilityMeasure Ω) (K : Op) (F T : Ω → Op) (k : I) :=
  WickSlot P K F T 0 0 0 k k 0 +
  WickSlot P K F T 0 k 0 0 k 0 +
  WickSlot P K F T k 0 0 0 0 k

private theorem slot_bound (h : FreeSymbol K m s) (hg : 0 < γ) (hd : 0 ≤ D)
    (hf : Tones W F (fun _ => γ))
    (ht : Tones W T (fun k => D*weight s k))
    (hr : FourthOp P F) (hu : FourthOp P T)
    (i j k l r v : I) (h₁ : weight s (j-i) ≤ C)
    (h₂ : weight s (-(l-k)) ≤ C) (h₃ : weight s (-(v-r)) ≤ C) :
    ‖WickSlot P K F T i j k l r v‖ ≤ 8*γ^3*D*(s*C) := by
  let L := 2*γ^3*D*(s*C)
  have he (u) (hv : weight s u ≤ C) : s*(D*weight s u*γ*(γ*γ+γ*γ)) ≤ L := by
    have hs := h.positive
    unfold L
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hs.le)
      (by positivity : 0 ≤ 2*γ^3*D)
    exact le_trans (le_of_eq (by ring)) hu
  have hs := h.positive
  have ha := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ s*γ^3*D)
  have hb := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ s*γ^3*D)
  have t₁ := h.contraction (hf k l) (hf r v) ht hf hu hr i j
  have t₂ := h.contraction (hf k l) (hf r v) hf ht hr hu i j
  have t₃ := (h.contraction (ht i j) (hf r v) hf hf hr hr k l).trans (he _ h₁)
  have t₄ := (h.contraction (ht i j) (hf k l) hf hf hr hr r v).trans (he _ h₁)
  unfold WickSlot
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add t₁ t₂)) t₃)) t₄).trans ?_)
  dsimp only [L]
  linarith only [ha,hb]

theorem minus_weight (k : I) : weight s (-k) = weight s k := by
  have hh : frequency (-k) = frequency k := by
    unfold frequency
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [periodicFrequency,gridPoint,Pi.neg_apply]
    push_cast
    ring
  rw [weight,hh]
  rfl

theorem leading_bound (h : FreeSymbol K m s) (hg : 0 < γ) (hd : 0 ≤ D)
    (hf : Tones W F (fun _ => γ))
    (ht : Tones W T (fun k => D*weight s k))
    (hr : FourthOp P F) (hu : FourthOp P T) :
    Tangent.Cubic.Price s (24*γ^3*D) (WickLeading P K F T) := by
  refine ⟨h.positive,by positivity,fun k => ?_⟩
  have hn := weight_one h.positive k
  have hw : weight s 0 = 1 := by simp [weight,frequency,periodicFrequency,gridPoint]
  have hl := slot_bound (C:=weight s k) h hg hd hf ht hr hu
  have h₁ := hl 0 0 0 k k 0 (by simpa only [sub_zero,hw] using hn)
    (by simp [minus_weight]) (by simp)
  have h₂ := hl 0 k 0 0 k 0 (by simp)
    (by simpa only [sub_zero,neg_zero,hw] using hn) (by simp)
  have h₃ := hl k 0 0 0 0 k (by simp [minus_weight])
    (by simpa only [sub_zero,neg_zero,hw] using hn) (by simp [minus_weight])
  unfold WickLeading
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans ?_)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Tangent.Cubic.warm_le h.positive.le k) (by positivity))
  rw [weight]
  ring

end Critical.Trajectory.FirstContact.Outer.Start
