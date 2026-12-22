import PaperAlignment.CommonPhiMicroLayer
import PaperAlignment.CommonPhiRadiusBank

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRadiusCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}


open Micro
local notation "c₀" => cutoffGreenSymbol (a.grid.t (j+1)) 1

theorem price_ge_start (j : ℕ) (u : UnitTorusL2) :
    Micro.price (h.phase 0 z) u ≤ Micro.price (h.phase j z) u := by
  induction j with
  | zero => exact le_rfl
  | succ k ih =>
    let g := m.rawRule W a.grid (α₀) (⌊n⌋₊:ℝ)
    let hn := a.rolling_good.2.1.1
    let b := h.allowed.base
    let V := Phi.change g a.grid hₐ hn b z k
    have hv := Micro.insertion V (a.grid.pos (k+1)) (Phi.correction_bound g a.grid hₐ hn b z k)
    have he : h.phase (k+1) z = h.phase k z + V.U := rfl
    refine ih.trans ?_
    rw [he,Micro.price,Micro.price,ContinuousLinearMap.add_apply,inner_add_left,Complex.add_re]
    exact le_add_of_nonneg_right (hv.positive u)

private theorem radius_ray_bound {a : Window} {δ : ℝ} (u : Ray a δ)
    {Z : Type} [MeasurableSpace Z] (d : Sample Z) (ω : Z) (he : a.A = d.A ω)
    (hp : Principal d.ref) {X : UnitTorusOperator} {K : ℝ} (hk : a.t*‖X‖ ≤ K)
    (hx : Micro.price X u.low.u ≤ Micro.price (d.V ω) u.low.u) :
    a.t * free_energy u.low.u ≤ 4/3*(6*δ+K) := by
  have hh := u.low.energy
  have hv := (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) (X u.low.u) (u.low.u:UnitTorusL2)).trans
      (mul_le_mul_of_nonneg_right (X.le_opNorm _) (norm_nonneg _)))
  rw [u.low.unit,mul_one,mul_one] at hv
  unfold Screen.level Screen.form at hh
  simp only [he,Sample.apply,inner_add_left,Complex.add_re] at hh
  unfold Micro.price at hx
  unfold free_energy
  linarith only [hh,hk,mul_le_mul_of_nonneg_left (hp u.low.u) a.pos.le,
    mul_le_mul_of_nonneg_left ((abs_le.mp hv).1.trans hx) a.pos.le,
    mul_nonneg a.pos.le (Screen.corr_pos a.a a.pos u.low.u)]

include hj in
theorem seed_ray (i : Fin (a.grid.tiles j).n)
    (p : Ray (h.testWindow j i z) (4/3*(δ₀))) {K : ℝ}
    (hk : (τ) * ‖h.phase 0 z‖ ≤ K) :
    (τ) * free_energy p.low.u ≤ 4/3*(6*(4/3*(δ₀))+K) :=
  radius_ray_bound p (h.stage j) z rfl (h.principal_layer z j) hk (h.price_ge_start z j _)

def CostBarrier (q : Plan β) (m : Method q.setup) (M : ℕ) (C : ℝ) : Prop :=
  ∀ b : Shadow.Frame (10*q.setup.δ) q.setup.g (energyLimit q), (M:ℝ) ≤ b.w.L →
    b.w.width ≤ m.width.B*Real.sqrt b.w.t → b.w.width ≤ b.w.radius →
    b.w.probes = m.probes (Real.sqrt b.w.t) → Selection.scoreAt b.w b.p.y ≤ 2*m.H →
      4/3*(6*(4/3*(10*q.setup.δ))+C) < b.w.t * free_energy b.p.low.u

include hj in
theorem exclude_cost (hc : CostBarrier q m M C) (hn : (M:ℝ)/β ≤ n)
    (hw : m.width.B/m.C+1 ≤ n) (i : Fin (a.grid.tiles j).n)
    (hf : z ∈ h.localFailure j i) :
    C < (τ) * ‖h.phase 0 z‖ := by
  obtain ⟨p,hp,hs⟩ := h.witness z i hf
  have he : m.width.B ≤ m.C * (⌊n⌋₊:ℝ) := by
    rw [mul_comm m.C,←div_le_iff₀ m.size]
    linarith only [hw,Nat.lt_floor_add_one n]
  have hc' := hc (h.frame hj i z p hp) (h.period hj z i hn) le_rfl
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)) rfl hs
  exact lt_of_not_ge fun hk => not_lt_of_ge (h.seed_ray hj z i p hk) hc'

end PhiPlane
end Critical.Shield.Prescribed
