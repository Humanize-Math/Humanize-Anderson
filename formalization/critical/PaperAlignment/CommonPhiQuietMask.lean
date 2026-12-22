import PaperAlignment.CommonPhiQuietGap

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiQuietMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "f₀" => Mass.unitVector

theorem quiet_mask (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H) (hd : 6*(δ₀) ≤ 1/4)
    (hv : (τ)*‖h.phase j z‖ ≤ 1/4) : h.mask j z = 0 := by
  ext y
  have ht := a.grid.pos (j+1)
  have hw := Real.sqrt_pos.mpr ht
  have hB : 0 < m.width.B := lt_of_lt_of_le (by norm_num) m.width.wide
  by_contra hf
  obtain ⟨x,_,hx⟩ := (h.node j).active m.d hw (m.input W a.grid ⌊n⌋₊ j) z y hf
  have hg : Screen.Lower (α₀) (Screen.form ((h.stage j).A z)) (τ) (1/4) :=
    quiet_gap ht (h.stage j) z (h.principal_layer z j) hv hₐ
  apply hx
  apply decision_zero m.pos (mul_pos (by norm_num) q.setup.pos)
  · change (m.probes _).run (h.stage j) (α₀) (τ) _ z x ≤ _
    rw [hb]
    exact (b.bound (h.stage j) (α₀) z ht (by norm_num : (0:ℝ) < 1/4) hg _ _ _).trans
      (by linarith only [hH])
  · exact hd.trans (quiet_ray ht (mul_pos hB hw) x hg)

theorem quiet_phase (b : Bank) (hb : m.probes = b.tests) (hH : 4 ≤ m.H)
    (hd : 6*(δ₀) ≤ 1/4) (hj : j ≤ a.grid.k) (hv : a.grid.t j * ‖h.phase 0 z‖ ≤ 1/4) :
    h.phase j z = h.phase 0 z := by
  induction j with
  | zero => rfl
  | succ i ih =>
    have he := ih (Nat.le_of_succ_le hj) ((mul_le_mul_of_nonneg_right
      (a.grid.increasing (Nat.le_succ i) hj) (norm_nonneg _)).trans hv)
    have hq := h.quiet_mask z b hb hH hd (j:=i) (by rwa [he])
    rw [h.evolve,hq,map_zero,add_zero,he]

end PhiPlane
end Critical.Shield.Prescribed
