import Critical.TangentDuoTwinCharge
import Critical.TangentDuoTwinPlate
import Critical.AnnulusFreeGradientMatchedTest
import Critical.AnnulusFreeGradientSingle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoTwinMirrorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [StandardBorelSpace Ω]

def TwinMirror (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j)
    (n l : ℕ) (M κ θ : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  let v := h.contact hj.le ht
  let hτ : 0 < v.S/16 := by linarith only [v.positive]
  let L := 256*(1+|M|)*Real.log A/(n:ℝ)
  let r := Real.exp t
  let Z := gradientSize A θ
  let G := w.2.1.2.1*Z
  let δ := κ/8
  ∀ (u : UnitTorus) (i : FreeSum.Cell n),
    ∀ᵐ z ∂Twin.law (ν₀) (OffBall.rawInfo W (closedBall (tile u i) (L/4))).le,
      z.1 ∉ E → z.2 ∉ E →
      h.EnergyBound (coord l) j G z.1 ∧ h.EnergyBound (coord l) j G z.2 ∧
      (∀ a, h.beamLedger l j z.2 δ r G a) ∧
      (∀ x, ScaledEighth (column v z.1 hτ x) x (4*δ) r Z) ∧
      (∀ x, ScaledEighth (column v z.2 hτ x) x (4*δ) r Z) ∧
      ∀ p ∈ FreeSum.patch (1/(n:ℝ)) (M*Real.log A) 0,
        let q := View.baseAt u i p
        (∀ x ∈ ({q.1,q.2} : Set UnitTorus), ScaledEighth
          ((((ε₀)⁻¹:ℝ):ℂ) • (column v z.1 hτ x - column v z.2 hτ x))
            x (4*δ) r Z) ∧
        ∀ a, h.gradientNearby l j z.1 z.2 a q.2 ((ε₀)*G) (L/16)

omit [StandardBorelSpace Ω] in
theorem twin_separated {r : ℝ} (hr : 0 < r) (ha : r ≤ 2*(1/(n:ℝ))) (hA : 1 ≤ A)
    (hκ : 0 < κ) (hm : 6 ≤ (κ/2)*M) :
    Real.exp (-(κ/8)*((256*(1+|M|)*Real.log A/(n:ℝ)/16)/r)) ≤ ε₀ := by
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (Board.pair_separation hr (by positivity : 0 < κ/2) hA hm)
  have hz : 0 ≤ 256*(1+|M|)*Real.log A := by have := Real.log_nonneg hA; positivity
  have hw := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hz) hκ.le
  rw [← mul_div_assoc,← mul_div_assoc _ (256*(1+|M|)*Real.log A*r/16) r]
  refine div_le_div_of_nonneg_right ?_ hr.le
  simp only [div_eq_mul_inv] at hw ⊢
  linarith only [hw]

theorem twin_mirror (hj : j < s.grid.k) (ht : t ∈ s.grid.arc j) (hA : 2 ≤ A)
    (ha : Real.exp t ≤ 2*(1/(n:ℝ))) (hκ : 0 < κ) (hm : 6 ≤ (κ/2)*M)
    (hθ : 0 < θ) (hplate : h.TwinPlate hj ht n M K H κ)
    (hentry : h.TwinIngress hj.le d l (Real.exp t) K H γ c C ξ κ θ)
    {E : Set (ℕ → Ω)} (hgood : ∀ᵐ z ∂ν₀, z ∉ E → z ∈ h.safe j ∧
      h.TightAt hj.le z d K γ c C ξ ∧
      h.SingleRows (h.contact hj.le ht) j d κ (Real.exp t) A θ z) :
    h.TwinMirror hj ht n l M κ θ E := by
  have hA' : 1 ≤ A := by linarith only [hA]
  have hr := Real.exp_pos t
  have hh : 1 ≤ gradientSize A θ := by
    unfold gradientSize localCap
    exact Real.one_le_rpow hA' (by positivity)
  have he := twin_separated hr ha hA' hκ hm
  let L := 256*(1+|M|)*Real.log A/(n:ℝ)
  have hL : 0 ≤ L/16 := by have := Real.log_nonneg hA'; unfold L; positivity
  have hz := h.resolved_safe l hj.le
  unfold TwinMirror
  dsimp only
  intro u i
  let hu := (OffBall.rawInfo W (closedBall (tile u i) (L/4))).le
  filter_upwards [hplate u i,(Twin.first ν₀ hu).quasiMeasurePreserving.ae hgood,
    (Twin.second ν₀ hu).quasiMeasurePreserving.ae hgood,
    (Twin.first ν₀ hu).quasiMeasurePreserving.ae hz,
    (Twin.second ν₀ hu).quasiMeasurePreserving.ae hz] with z hp h₁ h₂ h₃ h₄ hz₁ hz₂
  obtain ⟨hs,hg,hc⟩ := h₁ hz₁
  obtain ⟨hs',hg',hc'⟩ := h₂ hz₂
  have hz₀ := hentry z.1 hg hs (h₃ hs) hc.1
  have hz₀' := hentry z.2 hg' hs' (h₄ hs') hc'.1
  refine ⟨hz₀.1,hz₀'.1,hz₀'.2.1,fun x => ?_,fun x => ?_,?_⟩
  · exact (hc.2 x).1.relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hκ])
      (zero_le_one.trans hh) le_rfl
  · exact (hc'.2 x).1.relax hr (show 4*(κ/8) ≤ 4*κ by linarith only [hκ])
      (zero_le_one.trans hh) le_rfl
  intro p hpp
  obtain ⟨he₀,hb,hb',hb'',he'⟩ := hp p hpp
  refine ⟨?_,hz₀.2.2 z.2 hg' hs' (h₄ hs') hc'.1 _ _ hL he hb hb' hb'' he'⟩
  intro x hx
  have hd := (hc.2 x).2.1.agreement_unweighted (hc'.2 x).2.1 hA hr hκ.le
    (hc.2 x).2.2 (hc'.2 x).2.2 (he₀ x hx)
  exact hd.relax hr le_rfl zero_le_one hh

end Room
end Gauge
end Critical.Shield.Method.Vary
