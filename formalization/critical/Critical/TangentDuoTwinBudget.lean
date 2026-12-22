import Critical.TangentDuoTwinMirror
import Critical.AnnulusFreeGradientDimensions
import Critical.AnnulusFreeGradientNeighbour

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTwinBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)

namespace Room
open Shot.Backheat Board FreeSum
variable {κ γ c ξ H : ℝ} {k l : ℕ}

variable {n d : ℕ} {t : ℝ} (h : s.Room w)
open Metric Alarm.OffBall Even.Pieces
local notation "ε₀" => 1/A^12

variable {r g G Z : ℝ}

theorem twin_payment (a : Contact (ℕ → Ω) β)
    (hk : 0 < κ) (hr : 0 < r) (hu : r ≤ 1/2) (ha : a.S = r^2) (hA : 1 ≤ A)
    (hZ : 0 ≤ Z) (hg : 0 ≤ g) (hC : 0 ≤ C) (hY : 0 ≤ G)
    (hp : columnAllowance q.setup hk C G G ≤ Z) (hc : 5*Z ≤ A) :
    let hk' := mul_pos (by norm_num : (0:ℝ) < 4) hk
    (a.base^2)⁻¹ *
      (5*(ε₀)*plainPrice q.setup hk' r C (smoothingMoment (4*κ) r G)
        (baseMoment hk' r G) g (g*G)) ≤ g/A^11/r^6 := by
  intro hk'
  have hA' := zero_lt_one.trans_le hA
  have he := dimension_fee q.setup hk hr hu ha hY hg hC hZ hp
  have hm : plainPrice q.setup hk' r C (smoothingMoment (4*κ) r G)
        (baseMoment hk' r G) g (g*G) ≤
      packageCost q.setup hk' r C (smoothingMoment (4*κ) r G)
        (baseMoment hk' r G) (Real.exp (4*κ)*|g|) (q.setup.M*(g*G)) := by
    unfold plainPrice packageCost
    exact add_le_add (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp_iff.mpr (by positivity)))
      (Real.sqrt_nonneg _)) le_rfl
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (a.base^2)⁻¹)).trans he)
    (by positivity : 0 ≤ 5*(ε₀))).trans ?_
  have hw : 5*(ε₀)*Z ≤ 1/A^11 := by
    calc
      _ = 5*Z*(1/A^12) := by ring
      _ ≤ A*(1/A^12) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp; ring
  refine le_trans (b := g*(5*(ε₀)*Z)/r^6) (le_of_eq (by ring)) ?_
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw hg)
    (by positivity)).trans_eq (by ring)

variable [StandardBorelSpace Ω]
theorem twin_kernel (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (hA : 1 ≤ A) (ha : Real.exp t ≤ 2*(1/(n:ℝ))) (hb : 1/(n:ℝ) ≤ Real.exp t)
    (hk : 0 < κ) (hm : 6 ≤ (κ/2)*M)
    {E : Set (ℕ → Ω)} (hmirror : h.TwinMirror hj ht n l M κ θ E)
    (hu : Real.exp t ≤ 1/2) (ht' : Real.sqrt (s.grid.t j) ≤ 2*Real.exp t)
    (hs : (h.contact hj.le ht).S = (Real.exp t)^2)
    (hg : 0 ≤ w.2.1.2.1) (hC : 0 ≤ C)
    (hY : 0 ≤ gradientSize A θ) (hZ : 0 ≤ Z)
    (hp : columnAllowance q.setup (by positivity : 0 < κ/8) C
      (gradientSize A θ) (gradientSize A θ) ≤ Z)
    (hc : 5*Z ≤ A)
    {b : ℝ} (h₁ : 1 ≤ b) (h₂ : (j:ℝ) ≤ b)
    (hthin : ∀ᵐ z ∂ν₀, z ∉ E → z ∈ h.safe j ∧
       ThinPrefix s.grid (fun i => h.frozenMask i z) j (b+2) C) :
    let v := h.contact hj.le ht
    let hτ : 0 < v.S/16 := by linarith only [v.positive]
    let L := 256*(1+|M|)*Real.log A/(n:ℝ)
    ∀ (u : UnitTorus) (i : FreeSum.Cell n),
      ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile u i) (L/4))).le,
        z.1 ∉ E → z.2 ∉ E → ∀ a : Directions l,
        ∀ p ∈ FreeSum.patch (1/(n:ℝ)) (M*Real.log A) 0,
          ‖physicalHeatSmoothedKernel hτ (sandwiched v z.1 (h.jointRate (coord l) j z.1 a) -
            sandwiched v z.2 (h.jointRate (coord l) j z.2 a)) (View.baseAt u i p)‖ ≤
            w.2.1.2.1*‖a‖/A^11/(1/(n:ℝ))^6 := by
  let v := h.contact hj.le ht
  let L := 256*(1+|M|)*Real.log A/(n:ℝ)
  dsimp only
  intro u i
  have hr := Real.exp_pos t
  have hk' : 0 < 4*(κ/8) := by positivity
  have hL : 0 ≤ L/16 := by have := Real.log_nonneg hA; unfold L; positivity
  have he : Real.exp (-(4*(κ/8))*(L/16/Real.exp t)) ≤ ε₀ := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (twin_separated hr ha hA hk hm)
    exact mul_le_mul_of_nonneg_right (by linarith only [hk]) (div_nonneg hL hr.le)
  have hq := twin_payment (q:=q) v (by positivity : 0 < κ/8) hr hu hs hA hZ hg hC hY hp hc
  let e := (OffBall.rawInfo W (closedBall (tile u i) (L/4))).le
  have hex := h.expresses_safe (coord l) hj.le
  filter_upwards [hmirror u i,(Twin.first ν₀ e).quasiMeasurePreserving.ae hthin,
    (Twin.second ν₀ e).quasiMeasurePreserving.ae hthin,
    (Twin.first ν₀ e).quasiMeasurePreserving.ae hex,
    (Twin.second ν₀ e).quasiMeasurePreserving.ae hex] with z hz ht₁ ht₂ hex₁ hex₂ h₃ h₄ a p h₅
  obtain ⟨hd,hd',_,hcol,hcol',hne⟩ := hz h₃ h₄
  obtain ⟨h₆,h₇⟩ := hne p h₅
  obtain ⟨hy⟩ := h.heated_neighbour hj.le hr hu h₁ h₂ hC ht' hk'
    (mul_nonneg hg hY) he hd hd' (ht₁ h₃).2 (ht₂ h₄).2
    (fun x => (hcol x).heat hj.le hr ht' hk')
    (fun x => (hcol' x).heat hj.le hr ht' hk')
    (fun x hx => (h₆ x hx).heat hj.le hr ht' hk') (h₇ a) hq
  refine (hy.diff (hex₁ (ht₁ h₃).1) (hex₂ (ht₂ h₄).1) hk'.le hr).trans ?_
  have ha' : 0 < 1/(n:ℝ) := by linarith only [ha,hr]
  refine le_trans (b := w.2.1.2.1*‖a‖/A^11/(Real.exp t)^6) (le_of_eq (by ring)) ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ ha'.le hb _)

end Room
end Gauge
end Critical.Shield.Method.Vary
