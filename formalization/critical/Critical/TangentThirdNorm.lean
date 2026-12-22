import Critical.TangentThirdWarmWeight


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextNormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

/-! In a constant-mode covariance both ends of a connector have one
external frequency zero.  The measured cubic coefficient therefore has
only the slots (0,0), (0,k), (k,0).  The scale variable s is the square
of the radius.  The weight pays for one kinetic factor and the
pair of heat factors retained on the external frequency. -/

def weight (s : ℝ) (k : I) := warmWeight s k

theorem weight_pos (hs : 0 < s) (k : I) : 0 < weight s k :=
  hs.trans_le (warm_small hs.le k)

theorem weight_mono (hs : 0 < s) (hst : s ≤ t) (k : I) :
    weight s k ≤ s/t*weight t k :=
  warm_monotone hs hst k

def charge (s : ℝ) (F : I → ℂ) : ℝ := ⨆ k, ‖F k‖ / weight s k

structure Price (s C : ℝ) (F : I → ℂ) : Prop where
  positive : 0 < s
  nonnegative : 0 ≤ C
  bound : ∀ k, ‖F k‖ ≤ C*weight s k

variable {F G : I → ℂ}

theorem Price.upper (h : Price s C F) : charge s F ≤ C :=
  ciSup_le fun k => (div_le_iff₀ (weight_pos h.positive k)).mpr (h.bound k)

theorem Price.sharp (h : Price s C F) : Price s (charge s F) F := by
  have hh (k) : ‖F k‖/weight s k ≤ charge s F :=
    le_ciSup (f:=fun i => ‖F i‖/weight s i) (show BddAbove _ from
      ⟨C,by rintro _ ⟨i,rfl⟩;exact (div_le_iff₀ (weight_pos h.positive i)).mpr (h.bound i)⟩) k
  exact ⟨h.positive,(div_nonneg (norm_nonneg _) (weight_pos h.positive 0).le).trans (hh 0),
    fun k => (div_le_iff₀ (weight_pos h.positive k)).mp (hh k)⟩

theorem Price.add (h : Price s C F) (g : Price s M G) :
    Price s (C+M) (F+G) := by
  refine ⟨h.positive,add_nonneg h.nonnegative g.nonnegative,fun k => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.bound k) (g.bound k))

theorem Price.scale (h : Price s C F) (a : ℝ) :
    Price s (|a| * C) (a • F) := by
  refine ⟨h.positive,mul_nonneg (abs_nonneg _) h.nonnegative,fun k => ?_⟩
  rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound k) (abs_nonneg _)

theorem Price.weaken (h : Price s C F) (hc : C ≤ M) :
    Price s M F :=
  ⟨h.positive,h.nonnegative.trans hc,fun k => (h.bound k).trans
    (mul_le_mul_of_nonneg_right hc (weight_pos h.positive k).le)⟩

/-- Keeping the same three Fourier slots across the heat evolution costs
exactly the square of the ratio of radii. -/
theorem Price.free (h : Price s C F) (hst : s ≤ t) : Price t (s/t*C) F := by
  have hs := h.positive
  have ht := hs.trans_le hst
  have hc := h.nonnegative
  refine ⟨ht,by positivity,fun k => (h.bound k).trans ?_⟩
  rw [mul_comm (s/t),mul_assoc]
  exact mul_le_mul_of_nonneg_left (weight_mono hs hst k) hc

theorem Price.advance (h : Price s C F) (hst : s ≤ t) (cost : Price t M (G-F)) :
    charge t G ≤ s/t*charge s F+M := by
  have hh := ((h.sharp.free hst).add cost).upper
  rwa [add_sub_cancel] at hh

theorem Price.connector (h : Price s C F) (p : I → ℂ)
    (hp : Summable (fun k => ‖p k‖ * weight s k)) :
    ‖∑' k, p k*F k‖ ≤ (∑' k, ‖p k‖ * weight s k)*C := by
  have hh := hp.mul_right C
  rw [← tsum_mul_right]
  have hu (k) : ‖p k*F k‖ ≤ ‖p k‖*weight s k*C := by
    rw [norm_mul,mul_assoc, mul_comm (weight s k)]
    exact mul_le_mul_of_nonneg_left (h.bound k) (norm_nonneg _)
  have he := Summable.of_norm_bounded _ hh hu
  exact (norm_tsum_le_tsum_norm he.norm).trans (he.norm.tsum_le_tsum hu hh)

end Critical.Tangent.Cubic
