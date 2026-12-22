import Critical.TransitFixedRitz
import Critical.TransitFixedCompression
import Critical.TransitEndProjected

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedProjectionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Critical.Shield.Frozen
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}

private theorem projection_radius {A τ t η d C H : ℝ} (hA : 2 ≤ A)
    (ht : 0 < t) (hτ' : τ ≤ 1) (hη : 0 ≤ η) (hd : 0 < d)
    (hC : 0 < C) (hC' : C ≤ A) (hl : (4*(η+56)+4)/d ≤ H) :
    C*Real.exp (-d*(H*(⌊A⌋₊:ℝ)*t/t))*τ < Real.exp (-(η+56)*A)^2 := by
  have hc : C < Real.exp A := by linarith only [hC',Real.add_one_le_exp A]
  have h₁ : A/2 ≤ (⌊A⌋₊:ℝ) := by linarith only [hA,Nat.lt_floor_add_one A]
  have h₂ : (4*(η+56)+4)*(A/2) ≤ H*d*(⌊A⌋₊:ℝ) :=
    mul_le_mul ((div_le_iff₀ hd).mp hl) h₁ (by linarith only [hA]) (by
      linarith only [hη,(div_le_iff₀ hd).mp hl])
  rw [mul_div_cancel_right₀ _ ht.ne']
  refine (mul_le_of_le_one_right (mul_pos hC (Real.exp_pos _)).le hτ').trans_lt ?_
  refine (mul_lt_mul_of_pos_right hc (Real.exp_pos _)).trans_le ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
  norm_num
  linarith only [h₂,hA]


/-- Changing only the matrix used for screening leaves the physical insertion
unchanged when the right hand side is transformed by the resolvent identity. -/
theorem frozen_projection (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) {b : ℝ} (hb : 0 < b)
    (K : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ L : ℝ, ∀ {β : ℝ} {q : Plan β}, q.setup.δ = δ → ∀ {m : Method q.setup}, L ≤ m.C → (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) →
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {G : KineticMatrix} (hG : matrixCube G (1/8))
      (ha : Above h.symbol (matrixHeat G hG)), let r := Real.sqrt (s.grid.t (j+1))
      ∀ (z : ℕ → Ω) (v : Input) (D : UnitTorusOperator) (x : UnitTorus)
        (i : Fin (m.probes r).m), let f := (m.probes r).p i x
          let p := Reference.adjusted h hj z ha f
          let c := h.frozenFace hj
          |Reference.slope h (matrixHeat G hG) j z v D (testing (m.C*(⌊A⌋₊:ℝ)*r) x) f -
            c.base^2*(⟪Shot.sandwich c z v.2.1 D p,p⟫_ℂ).re/s.grid.t (j+1)| ≤
        Real.exp (-η*A)*(‖kinetic v.2.1‖+‖D‖) := by
  obtain ⟨C,d,hC,hd,hh⟩ := frozen_ritz (W := W) (φ := φ) (B := B) hδ hb K
  refine ⟨(4*(η+56)+4)/d,?_⟩
  intro β q hq m hm hp
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [meshes (hπ.and hp) q.setup,eventually_ge_atTop C,
    compression_price W φ m B K] with A hA hC' ha s w h j hj G hG ha₀ r z v D x i f p c
  obtain ⟨h₁,h₂⟩ := hA s.grid j hj
  obtain ⟨h₃,h₄⟩ := hh hq h hj hG ha₀ h₁ h₂ z x i
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have he := projection_radius (show 2 ≤ A by linarith only [s.large])
    hr (s.grid.unit _ hj) hη hd hC hC' hm
  let e := Real.exp (-(η+56)*A)
  have hu : e ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [hη]) s.pos.le)
  refine (Reference.compression h hj z ha₀ v D f (by positivity) (Real.exp_pos _) hu he
    (h₄ (m.C*(⌊A⌋₊:ℝ)*r))).trans ?_
  rw [mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right (ha hj v D f h₃) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,← Real.exp_add,show 56*A+ -(η+56)*A = -η*A by ring]


end Gauge
end Critical.Shield.Method.Vary
