import Critical.TransitEndProjected
import Critical.TransitPointCrude

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndPrismInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot
variable (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator)
local notation "c₀" => h.faceContact hj
local notation "τ" => s.grid.t (j+1)
local notation "ρ" => Real.sqrt τ

def fullVector (x : UnitTorus) :=
  fun i => h.fullRate hj z v D ((m.probes ρ).p i x)

def insertedRate (f : UnitTorusL2) :=
  (c₀).base^2*(⟪sandwich (c₀) z v.2.1 D f,f⟫_ℂ).re/τ

def insertedVector (x : UnitTorus) :=
  fun i => h.insertedRate hj z v D ((m.probes ρ).p i x)

theorem ref_price (f : UnitTorusL2) :
    |h.fullRate hj z v D f - h.insertedRate hj z v D f| ≤
      128*‖kinetic v.2.1‖*‖f‖^2/β^2 := by
  have ht := s.grid.pos (j+1)
  have hb : 0 < β := (c₀).pos
  have hi : ‖(c₀).G z‖ ≤ τ/β := by
    rw [← h.face_time hj]
    exact ((c₀).solve z).choose_spec.2
  have he := ((c₀).G z).le_opNorm f
  rw [h.fullRate_eq,insertedRate,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_of_pos ht]
  refine (div_le_div_of_nonneg_right ((Local.quad_bound _ _).trans
    (mul_le_mul (h.drift_bound ht v) (pow_le_pow_left₀ (norm_nonneg _)
      (he.trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) 2) (sq_nonneg _)
      (by positivity))) ht.le).trans_eq ?_
  field_simp
  ring

theorem ref_vector_price {b K : ℝ} (hb : 0 < b) (hl : m.Localized ρ b K) (x : UnitTorus) :
    ‖h.fullVector hj z v D x - h.insertedVector hj z v D x‖ ≤
      128*‖kinetic v.2.1‖*K^2/β^2 := by
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  have hp := (weight_lower (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (Real.sqrt_le_one.mpr (s.grid.unit _ hj)) hb x ((m.probes ρ).p i x)).trans (hl x i)
  rw [Real.norm_eq_abs]
  exact (h.ref_price hj z v D _).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp _)
      (by positivity)) (sq_nonneg _))

end Room

open Shot
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

private theorem scalar_error {μ : Measure (ℕ → Ω)} {T : ℝ}
    {g u : (ℕ → Ω) → UnitTorusOperator}
    (h₁ : Cost μ (fun _ => T^2) T)
    (h₂ : Cost μ (fun z => ‖g z‖^2) T) (h₃ : Cost μ (fun z => ‖u z‖^2) T)
    {e : ℝ} (he : 0 ≤ e) :
    ∃ E : (ℕ → Ω) → ℝ, Cost μ (fun z => E z^2) (3*e*T) ∧
      ∀ z, e*(T+‖g z+u z‖) ≤ E z := by
  let F z := T^2+‖g z‖^2+‖u z‖^2
  have hp z : 0 ≤ F z := by unfold F; positivity
  let E z := Real.sqrt ((3*e^2)*F z)
  have eq : (fun z => E z^2) = fun z => (3*e^2)*F z :=
    funext fun z => Real.sq_sqrt (mul_nonneg (by positivity) (hp z))
  refine ⟨E,?_,?_⟩
  · rw [eq]
    refine ⟨((h₁.1.add h₂.1).add h₃.1).const_mul _,?_⟩
    unfold F
    have hi : Integrable (fun z => T^2+‖g z‖^2) μ := h₁.1.add h₂.1
    rw [integral_const_mul,integral_add hi h₃.1,integral_add h₁.1 h₂.1]
    exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁.2 h₂.2) h₃.2)
      (by positivity : 0 ≤ 3*e^2)).trans_eq (by ring)
  · intro z
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_add_le _ _)) he).trans ?_
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,mul_comm (3:ℝ),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
    unfold F
    nlinarith only [sq_nonneg (T-‖g z‖),sq_nonneg (T-‖u z‖),sq_nonneg (‖g z‖-‖u z‖)]



/-- Only the gate height, not the compression radius, enters the price
of the earlier physical variations. -/
theorem projected_jet (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K H κ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, L ≤ m.C → historyExponent m ≤ κ →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k), (∀ᶠ u in 𝓝 w, s.Room u) →
      ∀ {v : Input}, ‖v‖ ≤ Real.exp (8*A) → ∀ {U : (ℕ → Ω) → UnitTorusOperator},
      Cost ν₀ (fun z => ‖U z‖^2) (Real.exp (H*A)) →
      ∃ E : (ℕ → Ω) → ℝ, Cost ((ν₀).restrict (h.safe j)) (fun z => E z^2) (Real.exp (-η*A)) ∧
        ∀ (z : ℕ → Ω) (x : UnitTorus), let D := h.jet v s.surface j z + U z
          ‖h.physicalVectorRate j z v D x - h.fullVector hj z v D x‖ ≤ E z := by
  let R := |κ|+22+|H|
  have hR : 22 ≤ R := by unfold R; linarith only [abs_nonneg κ,abs_nonneg H]
  obtain ⟨L,hL⟩ := projected W φ q B hb K
    (show 0 ≤ η+R+1 by linarith only [hη,hR])
  refine ⟨L,?_⟩
  intro m hm hk hp
  filter_upwards [hL hm hp,account W φ m B] with A hA ha s w h j hj hw v hv U hu
  let T := Real.exp (R*A)
  let μ := (ν₀).restrict (h.safe j)
  let e := Real.exp (-(η+R+1)*A)
  have he : 0 < e := Real.exp_pos _
  have ht : 0 < T := Real.exp_pos _
  have h₁ : Cost μ (fun _ => T^2) T :=
    (show Cost ν₀ (fun _ => T^2) T from ⟨integrable_const _,by simp⟩).restrict
      (fun _ => sq_nonneg _) Measure.restrict_le_self
  have h₂ : Cost μ (fun z => ‖h.jet v s.surface j z‖^2) T := by
    refine (jet_crude h (ha s) hw hj.le hv).increase
      (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (by
      unfold R; linarith only [hk,le_abs_self κ,abs_nonneg H]) s.pos.le
  have h₃ : Cost μ (fun z => ‖U z‖^2) T := by
    refine (hu.restrict (ξ := μ) (fun _ => sq_nonneg _) Measure.restrict_le_self).increase
      (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (by unfold R; linarith only [le_abs_self H,abs_nonneg κ])
      s.pos.le
  have hs : ‖kinetic v.2.1‖ ≤ ‖v‖ :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans (norm_snd_le v)))
  have ht' : ‖kinetic v.2.1‖ ≤ T := hs.trans (hv.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hR]) s.pos.le)))
  obtain ⟨E,hE,hE'⟩ := scalar_error h₁ h₂ h₃ he.le
  refine ⟨E,hE.increase (by positivity) ?_,?_⟩
  · have hc : 3 ≤ Real.exp A := by linarith only [s.large,Real.add_one_le_exp A]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc he.le) ht.le).trans_eq ?_
    unfold T e
    rw [← Real.exp_add,← Real.exp_add]
    ring_nf
  · intro z x D
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    exact (hA h hj z v D x i).trans ((mul_le_mul_of_nonneg_left
      (add_le_add ht' le_rfl) he.le).trans (hE' z))

end Gauge
end Critical.Shield.Method.Vary
