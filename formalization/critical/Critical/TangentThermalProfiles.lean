import Critical.TangentThermalDecay
import Critical.SpatialWindow

/-! Compact approximation of the individual heat columns is stable
under pairing at two different length scales. -/
noncomputable section
namespace Critical.Shield.Alarm.Thermal
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter Readout Decay
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 650000

local notation "H" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {s w r κ γ η C D : ℝ} {x y : UnitTorus} {u v : H}

structure Profile (u : H) (x : UnitTorus) (r C γ : ℝ) : Prop where
  size : ‖u‖ ≤ C
  approx : ∀ R : ℝ, 0 ≤ R → Close u x (R*r) (C*Real.exp (-(γ*R)))

theorem Profile.nn (h : Profile u x r C γ) : 0 ≤ C := (norm_nonneg _).trans h.size

theorem Profile.pair (h : Profile u x r C γ) (h' : Profile v y w D η)
    (hw : 0 < w) (hr : r ≤ w) :
    ‖⟪u,v⟫_ℂ‖ ≤ 2*C*D*Real.exp (-(min γ η/3)*(dist x y/w)) := by
  have hc := h.nn
  have hd := h'.nn
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with he|he
  · rw [← he,zero_div,mul_zero,Real.exp_zero,mul_one]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (h.size.trans (by linarith))
      h'.size (norm_nonneg _) (by positivity))
  let R := dist x y/w/3
  have hR : 0 ≤ R := by unfold R; positivity
  have he' : R*r+R*w < dist x y := by
    have hh : R*w = dist x y/3 := by unfold R; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left hr hR,he,hh]
  refine ((h.approx R hR).inner (h'.approx R hR) he').trans ?_
  have h₁ : Real.exp (-(γ*R)) ≤ Real.exp (-(min γ η*R)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hR))
  have h₂ : Real.exp (-(η*R)) ≤ Real.exp (-(min γ η*R)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hR))
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc)
    h'.size (norm_nonneg _) (by positivity)) (mul_le_mul h.size
      (mul_le_mul_of_nonneg_left h₂ hd) (by positivity) hc)).trans_eq ?_
  rw [show -(min γ η/3)*(dist x y/w) = -(min γ η*R) by unfold R; ring]
  ring

theorem by_point (hγ : 0 < γ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w C : ℝ}, 0 < w → 0 ≤ C → ∀ (x : UnitTorus) (u : H),
      (∀ᵐ y ∂ν, ‖u y‖ ≤ C*Real.exp (-γ*(dist x y/w))) →
      Profile u x w (B*w^2*C) (γ/2) := by
  obtain ⟨B,hB,hb⟩ := Spatial.weighted_integral (half_pos hγ)
  refine ⟨B,hB,?_⟩
  intro w C hw hc x u h
  have hx (y : UnitTorus) : 0 ≤ dist x y / w := by positivity
  constructor
  · refine hb hw hc x _ ?_
    filter_upwards [h] with y hy
    exact hy.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hγ]) (hx y))) hc)
  intro R hR
  let S := testing (R*w) x
  have hs : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  let g := restrictedTorusL2 S hs u
  have hg : ⇑g =ᵐ[ν] S.indicator u := MemLp.coeFn_toLp _
  apply close_of_inside (g:=g)
  · filter_upwards [hg] with y hy hn
    rw [hy,Set.indicator_of_not_mem (show y ∉ S from hn)]
  rw [mul_assoc (B*w^2)]
  refine hb hw (by positivity) x _ ?_
  filter_upwards [hg,h,Lp.coeFn_sub u g] with y hy hu he
  rw [he,Pi.sub_apply,hy]
  by_cases hm : y ∈ S
  · rw [Set.indicator_of_mem hm,sub_self,norm_zero]
    positivity
  rw [Set.indicator_of_not_mem hm,sub_zero,mul_assoc,← Real.exp_add]
  have hr : R ≤ dist x y / w := (le_div_iff₀ hw).mpr
    ((le_of_not_ge (show ¬dist y x ≤ R*w from hm)).trans_eq (dist_comm y x))
  exact hu.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_left hr hγ.le])) hc)

end Critical.Shield.Alarm.Thermal
