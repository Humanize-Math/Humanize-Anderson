import Critical.TransitArcScalarSixPairs

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)


variable (V : Channels Ω) (k l j i : I)



variable (a : RealAxis.HeatSymbol) (t : ℝ)

variable {μ V a t}


open Shield.Alarm.Mass (radiusTime pos)
open Warm (veil shade shade_pos shade_weight veil_pos)
variable {D : ℝ} {x : Column}
local notation "s" => radiusTime t

theorem corner_finite (p : Column →L[ℂ] ℂ)
    (hd : 0 ≤ D)
    (h : ∀ i, veil (s) k l j * shade (s) i * ‖p (corner μ V k l j i)‖ ≤ (s)^2*D)
    (a : RealAxis.HeatSymbol) (u : Finset I) :
    veil (s) k l j * ‖∑ i ∈ u, coeff a t i * p (corner μ V k l j i)‖ ≤
      128*Stay.traceMass*(s*D) := by
  have ht := pos t
  have hz := veil_pos (s) k l j
  have hf : ∑ i ∈ u, ‖coeff a t i‖ * weight (s) i ≤ 128*Stay.traceMass :=
    ((connector_trace a t).1.sum_le_tsum u
      (fun i _ => mul_nonneg (norm_nonneg _) (weight_pos ht i).le)).trans (connector_trace a t).2
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hz.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ s*D))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul,mul_left_comm,mul_assoc ‖coeff a t i‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_of_mul_le_mul_left _ (shade_pos (s) i)
  rw [← mul_assoc, mul_comm (shade _ _) (veil _ _ _ _),← mul_assoc]
  refine (h i).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (shade_weight ht.le i) (by positivity : 0 ≤ s*D))

theorem corner_bound (p : Column →L[ℂ] ℂ) (hd : 0 ≤ D)
    (h : ∀ k l j i, veil (s) k l j * shade (s) i * ‖p (corner μ V k l j i)‖ ≤ (s)^2*D)
    (he : HasSum (fun i => coeff a t i • corners μ V k l j i) x) :
    veil (s) k l j * ‖p x‖ ≤ 384*Stay.traceMass*(s*D) := by
  have hz := veil_pos (s) k l j
  refine le_of_tendsto ((p.hasSum he).norm.const_mul _) (.of_forall ?_)
  intro u
  simp only [corners,map_smul,map_add,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) hz.le).trans ?_
  rw [mul_add,mul_add]
  have hb (m n v) (ha : veil (s) k l j = veil (s) m n v) :
      veil (s) k l j * ‖∑ i ∈ u, coeff a t i * p (corner μ V m n v i)‖ ≤
        128*Stay.traceMass*(s*D) := ha ▸ corner_finite m n v p hd (h m n v) a u
  exact (add_le_add (add_le_add (hb k j l (by unfold veil;ring))
    (hb j l k (by unfold veil;ring))) (hb l k j (by unfold veil;ring))).trans_eq (by ring)

end Critical.Tangent.Cubic.Feed.Scalar
