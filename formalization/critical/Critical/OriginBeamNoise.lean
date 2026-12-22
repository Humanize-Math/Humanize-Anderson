import Critical.OriginBeamMass

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovBeamNoiseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovBeamNoiseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

def clamp (z : ℕ → Ω) : Op :=
  torusMultiplication (clampedPotential B h.data.i.strength h.data.i.ε (h.noise z))

def baseMode := primary φ (Seed.copy W 0) h.data.i w.2.1.2.1

def noiseMode (z : ℕ → Ω) :=
  (sandwiched (c₀) (clamp h) 0 z).re -
    (⟪clamp h z unitVector,unitVector⟫_ℂ).re

theorem clamp_size (z : ℕ → Ω) :
    ‖clamp h z‖ ≤ B/h.data.i.ε^2 := by
  have hb := (s.start 0).hb
  exact (torusMultiplication_norm_le _).trans ((ContinuousMap.norm_le _ (by positivity)).mpr
    (clampedPotential_abs_le hb.le _ _))

theorem clamp_symm (z : ℕ → Ω) (u v : H) :
    ⟪clamp h z u,v⟫_ℂ = ⟪u,clamp h z v⟫_ℂ :=
  torusMultiplication_symmetric _ (fun x => by simp [clampedPotential]) _ _ |>.symm

theorem clamp_dry {z : ℕ → Ω} (hz : h.Dry z) :
    h.clippedJet z = -clamp h z ∧ clamp h z = h.fresh φ z := by
  have he : clampedPotential B h.data.i.strength h.data.i.ε (h.noise z) = h.raw z := by
    rw [(clampedPotential_eq_iff (s.start 0).hb.le _).mpr
      (fun x => ((h.dry_iff z).mp hz x).le)]
    exact ContinuousMap.ext fun x => (h.raw_apply z x).symm
  have hh : h.roughAt z = -clamp h z := by rw [clamp,he]; rfl
  exact ⟨by rw [clippedJet,if_pos hz,hh],neg_injective (hh.symm.trans (h.rough_eq z))⟩

theorem noise_on {z : ℕ → Ω} (hz : z ∈ h.safe (k₀)) :
    p.responseAt h (noiseMove w) 0 z =
      p.noiseMode h z + baseMode h z - (p.insertionAt h (noiseMove w) 0 z).re := by
  obtain ⟨h₁,h₂⟩ := clamp_dry h (h.safe_good hz).1
  have he : (⟪clamp h z unitVector,unitVector⟫_ℂ).re = baseMode h z := by
    rw [h₂,h.fresh_symm,fresh,freeNoise,ContinuousLinearMap.smul_apply,inner_smul_right,
      show h.data.g=w.2.1.2.1 from (values h.pos w.2.1 h.inside).2.1]
    rfl
  rw [p.noise_response h _ z hz,noiseMode,he,sub_add_cancel]
  unfold sandwiched quadratic
  rw [h₁,ContinuousLinearMap.neg_apply,inner_neg_left,Complex.neg_re,neg_neg]

theorem account_eq (S : ℝ) (hS : 0 < S) (X Y : (ℕ → Ω) → Op) (z : ℕ → Ω) :
    Room.account S X (fun u => lit h.data.i B S φ W u * Y u) z =
      ⟪X z unitVector,clamp h z (Y z unitVector)⟫_ℂ := by
  rw [Room.account,ContinuousLinearMap.mul_apply,lit,ContinuousLinearMap.smul_apply,inner_smul_right,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hS.ne')]
  rfl

theorem noise_mode_eq (z : ℕ → Ω) :
    let a := (c₀)
    let X := liftOp a
    let T := lit h.data.i B a.S φ W
    p.noiseMode h z =
      2*(Room.account a.S X T z).re + (Room.account a.S X (fun u => T u * X u) z).re := by
  intro a X T
  have hh : Room.account a.S X T z = ⟪X z unitVector,clamp h z unitVector⟫_ℂ := by
    rw [Room.account,show T z = (a.S:ℂ) • clamp h z from rfl,ContinuousLinearMap.smul_apply,
      inner_smul_right,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr a.positive.ne')]
  rw [hh]
  rw [show Room.account a.S X (fun u => T u * X u) z = _ from account_eq h _ a.positive X X z]
  rw [noiseMode,sandwiched,quadratic,wave_formula]
  change (⟪clamp h z (unitVector+X z unitVector),unitVector+X z unitVector⟫_ℂ).re - _ = _
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,
    Complex.add_re,clamp_symm h z (X z unitVector) unitVector,
    clamp_symm h z (X z unitVector) (X z unitVector),
    ← inner_conj_symm (clamp h z unitVector) (X z unitVector),Complex.conj_re]
  ring

theorem noise_mode_bound (d : Fit N A θ)
    (ht : (c₀).S = Tangent.Radii.radius N A θ 0 ^ 2)
    (z : ℕ → Ω) :
    |p.noiseMode h z| ≤ (B/h.data.i.ε^2)*((fixedPrice q B*A)^2+1) := by
  have hk := h.unit_state d p.bound p.arc ht z
  have hh (f : H) : |(⟪clamp h z f,f⟫_ℂ).re| ≤ B/h.data.i.ε^2*‖f‖^2 :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right ((clamp h z).le_of_opNorm_le (clamp_size h z) _)
        (norm_nonneg _)).trans_eq (by ring)))
  rw [noiseMode,sandwiched,quadratic,p.unit_wave,mul_add]
  have hb := (s.start 0).hb
  exact (abs_sub _ _).trans (add_le_add
    ((hh _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hk 2)
      (by positivity))) ((hh _).trans_eq (by rw [unit_norm,one_pow])))

theorem noise_cost
    (hf : Charged (Seed.product P) (Room.account (c₀).S (liftOp (c₀))
      (lit h.data.i B (c₀).S φ W)) M)
    (hk : Charged (Seed.product P) (Room.account (c₀).S (liftOp (c₀))
      (fun u => lit h.data.i B (c₀).S φ W u * liftOp (c₀) u)) M) :
    modeCost (Seed.product P) (p.noiseMode h) (3*M) := by
  rw [show p.noiseMode h = _ from funext (p.noise_mode_eq h)]
  exact (((modeCost.complex hf).mul 2).add (modeCost.complex hk)).relax
    (by rw [abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only)

end Shot
end Gauge
end Critical.Shield.Method.Vary

