import Critical.TransitArcScalarCoeff
import Critical.TransitArcScalarStrip
noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set Origin LinearFlow
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 450000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {W : Channels Ω} {Y : ℝ → Channels Ω}
variable {K A C N σ d e r b v R₀ R₁ E : ℝ} {x L Q : Coordinates.Kinetic}
local notation "H" => Origin.root N
variable {tick : ℕ → ℝ} {i j : ℕ} {y δ : ℝ} {B V : ℕ → ℝ → ℝ}


def Rotating (μ : Measure Ω) (a : RealAxis.HeatSymbol) (V : Channels Ω)
    (σ N : ℝ) (x L : Coordinates.Kinetic) (K A r t : ℝ) : Prop :=
  ∃ Q : Coordinates.Kinetic, ‖Q‖ ≤ 1 ∧ ‖K • Q-L‖ ≤ A/Origin.root N^2 ∧
    Errors μ a V (K*σ) N (Meter.leading x) (Meter.leadingMark x Q) r t

structure RotatingSize (N C K A : ℝ) : Prop where
  scale : 1 ≤ K
  fee : 0 ≤ A
  gain : 2*C^5*K ≤ Origin.root N^2
  room : 6720*(1+C^2*A) ≤ Origin.root N

theorem RotatingSize.eventually (C : ℝ) (hK : 1 ≤ K) (hA : 0 ≤ A) :
    ∀ᶠ N in atTop, RotatingSize N C K A := by
  filter_upwards [Origin.grows.eventually (eventually_ge_atTop (2*C^5*K)),
    Origin.grows.eventually (eventually_ge_atTop (6720*(1+C^2*A)))] with N hu hv
  have hh : 1 ≤ Origin.root N := by linarith only [hv,mul_nonneg (sq_nonneg C) hA]
  exact ⟨hK,hA,hu.trans (le_self_pow₀ hh (by decide)),hv⟩

theorem slope_unit (hc : Meter.LeadingBounds C) (hx : ‖x‖ ≤ Meter.radius)
    (U : Coordinates.Kinetic) :
    |Meter.leadingMark x U| ≤ C*‖U‖ := by
  by_cases hu : U = 0
  · simp [hu, Meter.leadingMark]
  have hp := norm_pos_iff.mpr hu
  have hq : ‖‖U‖⁻¹ • U‖ ≤ 1 := by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have he := (hc.2 x hx).2.2 _ hq
  rw [Meter.leadingMark,map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp,mul_comm _ C] at he
  exact he

theorem slope_price (hc : Meter.LeadingBounds C) (hx : ‖x‖ ≤ Meter.radius)
    (hq : ‖K • Q-L‖ ≤ A/(H)^2) :
    |K*Meter.leadingMark x Q - Meter.leadingMark x L| ≤ C*A/(H)^2 := by
  have he := slope_unit hc hx (K • Q-L)
  rw [Meter.leadingMark,map_sub,map_smul,smul_eq_mul] at he
  exact he.trans ((mul_le_mul_of_nonneg_left hq (zero_le_one.trans hc.1)).trans_eq
    (mul_div_assoc _ _ _).symm)

def Turning (C K A N d e r : ℝ) (b v : ℝ → ℝ) (t : ℝ) : Prop :=
  Range C N d e (b t) ∧ ∃ R₀ R₁ E,
    HasDerivAt b (d*b t^2 + R₀) t ∧
    HasDerivAt v (2*d*b t*v t + e*b t^2 + (R₁+E*b t^2)) t ∧
    |R₀|+|R₁| ≤ K*residual N r t ∧ |E| ≤ C*A/Origin.root N^2

theorem Rotating.turn (h : Rotating μ a (Y t) σ N x L K A r t) (hk : 1 ≤ K)
    (hc : Meter.LeadingBounds C) (hx : ‖x‖ ≤ Meter.radius)
    (hl : Loops μ a t Y)
    (hb : Range C N (Meter.leading x) (Meter.leadingMark x L) (base μ (Y t))) :
    Turning C K A N (Meter.leading x) (Meter.leadingMark x L) r
      (fun z => base μ (Y z)) (fun z => mark μ (Y z) σ) t := by
  obtain ⟨Q,_,hq,hr⟩ := h
  let d := Meter.leading x
  let e := Meter.leadingMark x Q
  let b := base μ (Y t)
  let v := mark μ (Y t) (K*σ)
  let R₀ := growth μ a t (Y t)-d*b^2
  let R₁ := response μ a t (Y t) (K*σ) - (2*d*b*v+e*b^2)
  have hp := zero_lt_one.trans_le hk
  have hr' : |R₀|+|R₁| ≤ residual N r t := hr
  have hm : mark μ (Y t) σ = K*v := by
    unfold v mark
    rw [mul_comm K σ,← div_div,mul_div_cancel₀ _ hp.ne']
  have hu : response μ a t (Y t) σ = K * response μ a t (Y t) (K*σ) := by
    unfold response
    rw [mul_comm K σ,← div_div,mul_div_cancel₀ _ hp.ne']
  refine ⟨hb,R₀,K*R₁,K*e-Meter.leadingMark x L,?_,?_,?_,slope_price hc hx hq⟩
  · dsimp only [R₀,b,d]
    rw [add_sub_cancel]
    exact base_deriv hl
  · convert mark_deriv hl σ using 1
    dsimp only
    rw [hu,hm]
    unfold R₁ b d
    ring
  rw [abs_mul,abs_of_pos hp]
  exact (add_le_add (le_mul_of_one_le_left (abs_nonneg _) hk) le_rfl).trans
    ((mul_add K _ _).symm.le.trans (mul_le_mul_of_nonneg_left hr' hp.le))

end Critical.Tangent.Cubic.Feed.Scalar

