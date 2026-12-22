import PaperAlignment.CommonSegmentLeg

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance commonSegmentFlatSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a m x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Seed Shield.Alarm.Mass
variable {b : Seed.Cover (Real.sqrt t)} {W : Fin b.n → ℝ}

variable [IsProbabilityMeasure μ] {Z : Fin b.n → Ω → ℝ}


variable {V S : Op} {c : ℝ}


variable {σ : ℝ}


variable {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

def segmentFlatMixed (t : ℝ) (a m : Coordinates.Kinetic) (s : ℝ) (U : Op) :=
  stripJet flatLeg t (segmentAt a m s) (-(a-m))*stripHeat flatLeg t*
    ((refSum t (segmentAt a m s) 0:ℂ) • U)*stripHeat flatLeg t

theorem segment_flat_product (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) (U : Op) :
    stripHeat flatLeg t*segmentFlatMixed t a m s U =
      (refSum t (segmentAt a m s) 0:ℂ) • (segmentConnector t a m s*U*stripHeat flatLeg t) := by
  rw [segmentFlatMixed,← mul_assoc,← mul_assoc,← mul_assoc,(segment_strip_connector flatLeg ht ha hm hs).pull,
    mul_smul_comm,smul_mul_assoc]

theorem segment_flat_normal (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hu : 0 ≤ A) : A/refSum t (segmentAt a m s) 0 ≤ t*A := by
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (segment_normal_green ht ha hm hs 0).2 hu

theorem segment_flat_undamp (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (h : Pinned (modShift k) (segmentFlatMixed t a m s U) e (Real.sqrt t) A)
    (hv : SmoothAt (modShift k) (stripHeat flatLeg t) (Real.sqrt t) C) :
    Pinned (modShift k) (segmentConnector t a m s*U*stripHeat flatLeg t) e (Real.sqrt t)
      (t*(4*(C*A))) := by
  have hd := h.left hv (Real.sqrt_nonneg t)
  rw [segment_flat_product ht ha hm hs] at hd
  exact (hd.unscale (refSum_pos ht (segment_norm ha hm hs) 0)).increase (Real.sqrt_nonneg t)
    (segment_flat_normal ht ha hm hs ((norm_nonneg _).trans hd.zero))

theorem segment_flat_measured (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hv : SmoothAt (modShift (direction i j)) (stripHeat flatLeg t) (Real.sqrt t) C)
    (hl : ∀ k, Switched i j k →
      ‖(stripHeat flatLeg t*U*stripHeat flatLeg t) (mode k)‖ ≤ t*B)
    (hmix : ∀ k, Switched i j k →
      Pinned (modShift (direction i j)) (segmentFlatMixed t a m s U) (mode k) (Real.sqrt t) (‖a-m‖*B/t)) :
    SegmentPinMeasured t a m s i j U ((4+40*C)*B) := by
  have he := flat_three (k:=direction i j) ht hu (direction_bound i j)
  have hg (l) (hh : Switched i j l) := segment_flat_undamp ht ha hm hs (hmix l hh) hv
  have hd : 10*(t*(4*(C*(‖a-m‖*B/t)))) ≤ 14000000*‖a-m‖*((4+40*C)*B) := by
    rw [show t*(4*(C*(‖a-m‖*B/t))) = 4*(C*(‖a-m‖*B)) by field_simp]
    linarith only [mul_nonneg (norm_nonneg (a-m)) hb,mul_nonneg hc (mul_nonneg (norm_nonneg (a-m)) hb)]
  refine segment_pin_damped ht (by positivity) ha hm hs ?_
    ((he.pin ht hu (hg _ (Or.inr rfl))).increase (Real.sqrt_nonneg _) hd) ?_
  · intro l hh
    have hj : |entry (mode l) (stripHeat flatLeg t*U*stripHeat flatLeg t)| ≤ t*B := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
      exact hl l hh
    refine (he.entry (strip_symmetric flatLeg t) hh hj).trans ?_
    linarith only [mul_nonneg hc (mul_nonneg ht.le hb)]
  intro l hh
  refine (he.recover (he.near hh) (hg l hh).zero).trans (le_trans ?_ hd)
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem segment_flat_wave (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hκ : 0 < κ) (hw : ∀ l, 1 ≤ W l) (hc : 0 ≤ C) (hσ : 0 ≤ σ)
    (hv : SmoothAt (modShift (direction i j)) (stripHeat flatLeg t) (Real.sqrt t) C)
    (hl : CellDecay b (stripHeat flatLeg t*U*stripHeat flatLeg t) κ (t*σ) W)
    (hg : CellDecay b (segmentFlatMixed t a m s U) κ (‖a-m‖*σ/t) W)
    (hd : ∀ k, Switched i j k → weightedNorm b W (mode k) ≤ A) :
    SegmentPinMeasured t a m s i j U ((4+40*C)*(σ*shellFactor κ*A)) := by
  have hw' := Real.sqrt_pos.mpr ht
  have hu' := Real.sqrt_le_one.mpr hu
  have he : 0 ≤ A := ((norm_nonneg _).trans (weighted_dominate hw _)).trans (hd _ (Or.inl rfl))
  have h₀ : 0 ≤ shellFactor κ := by
    have hh₀ := packing_nonneg κ
    have hh₁ := packing_nonneg (κ/2)
    have hh₂ := packing_nonneg (κ/2/2)
    unfold shellFactor
    positivity
  refine segment_flat_measured ht hu ha hm hs hc (by positivity) hv ?_ ?_
  · intro l hh
    have hp := hl.pin (direction i j) (by positivity) hw hw' hu' hκ (direction_bound i j)
      (mode l) (hd l hh)
    exact hp.zero.trans_eq (by ring)
  intro l hh
  have hp := hg.pin (direction i j) (by positivity) hw hw' hu' hκ (direction_bound i j)
    (mode l) (hd l hh)
  exact hp.increase hw'.le (le_of_eq (by ring))

theorem segment_flat_waves (ht : 0 < t) (hu : t ≤ 1) (ha : ‖a‖ ≤ 1/8) (hm : ‖m‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1)
    (hκ : 0 < κ) (hc : 0 ≤ C) (hσ : 0 ≤ σ) (hA : 0 < A)
    (hv : SmoothAt (modShift (direction i j)) (stripHeat flatLeg t) (Real.sqrt t) C)
    (he : ∀ l, Energy ν (Z l) A) (hw : ∀ z l, 1 ≤ Z l z)
    (hl : ∀ᵐ z ∂μ₀, CellDecay b (stripHeat flatLeg t*P z*stripHeat flatLeg t) κ (t*σ)
      (fun l => Z l z))
    (hg : ∀ᵐ z ∂μ₀, CellDecay b (segmentFlatMixed t a m s (P z)) κ (‖a-m‖*σ/t) (fun l => Z l z)) :
    ∃ Y : Ω → ℝ, Integrable Y μ₀ ∧ (∫ z, Y z ∂μ₀) ≤ (4+40*C)*(σ*shellFactor κ*(A+A)) ∧
      ∀ᵐ z ∂μ₀, SegmentPinMeasured t a m s i j (P z) (Y z) := by
  have hmem (l) : MemLp (Z l) 2 μ₀ :=
    (memLp_two_iff_integrable_sq (he l).meas.aestronglyMeasurable).mpr (he l).int
  have hr := fun l => (he l).bound
  let k := direction i j
  let F := weightAt b Z (mode k)
  let G := weightAt b Z (mode (-k))
  have h₀ : 0 ≤ shellFactor κ := by
    have hh₀ := packing_nonneg κ
    have hh₁ := packing_nonneg (κ/2)
    have hh₂ := packing_nonneg (κ/2/2)
    unfold shellFactor
    positivity
  obtain ⟨hf,hf'⟩ := weight_mean hmem hA hr _ ((torusOperatorMode_orthonormal 1).norm_eq_one k)
  obtain ⟨hh,hh'⟩ := weight_mean hmem hA hr _ ((torusOperatorMode_orthonormal 1).norm_eq_one (-k))
  have hi : Integrable (fun z => (4+40*C)*(σ*shellFactor κ*(F z+G z))) μ₀ :=
    ((hf.add hh).const_mul _).const_mul _
  refine ⟨_,hi,?_,?_⟩
  · rw [integral_const_mul,integral_const_mul,integral_add (show Integrable F μ₀ from hf)
      (show Integrable G μ₀ from hh)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add hf' hh') (by positivity)) (by positivity)
  filter_upwards [hl,hg] with z hl' hg'
  refine segment_flat_wave ht hu ha hm hs hκ (hw z) hc hσ hv hl' hg' ?_
  intro l hx
  rcases hx with rfl|rfl
  · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

end Critical.LinearFlow.Meter
