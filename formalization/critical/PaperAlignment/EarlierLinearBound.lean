import PaperAlignment.EarlierNearReadings
import PaperAlignment.EarlierNearBudget
import PaperAlignment.EarlierLinearInterval

/-! The physical, untruncated T:supp estimates for the near-motion terms. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)



local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y


variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

variable {E : Set (ℕ → Ω)} {X : TangentV} {H γ K₀ : ℝ}





variable {η Z α : ℝ}

def motionBoundary (φ : UnitTorusMollifier) (m : Method q.setup) :=
  max 4 (4*(φ.radius+m.d.φ.radius))

def motionAmount (X : TangentV) (H κ η Z K₀ m₀ : ℝ) (l : ℕ) :=
  2*(Real.exp (-(η*(m₀-motionBoundary φ m)))*
    ((1+motionPolynomial N θ Z κ)*d.paperMajor X H l) + 6*(Real.exp (-K₀*A)*H))

def MotionFull (i k l : ℕ) (X : TangentV) (H κ η Z K₀ : ℝ) :=
  ∀ (u : PT) (m₀ : ℝ), 0 ≤ m₀ →
    (m₀*obsR ≤ dist u.1 u.2 → Bound ((ν₀).restrict ((h₀).safe (obs))) 128
      (d.annularEntry e i k X u) (d.motionAmount X H κ η Z K₀ m₀ l)) ∧
    ∀ R : ℝ, m₀*obsR ≤ R →
      (motionBoundary φ m ≤ m₀ → ∀ j ∈ Finset.Ico i k, m₀/2*obsR + motionWindow M N θ * rad j ≤ R) →
      ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (testing R u.1)).space] Y ∧
        Bound ((ν₀).restrict ((h₀).safe (obs))) 128 (fun z => d.annularEntry e i k X u z - Y z)
          (d.motionAmount X H κ η Z K₀ m₀ l)

theorem earlier_motion_all_distances
    (hk : k ≤ endIndex) (hl : l ≤ endIndex)
    (hH : 0 ≤ H) (hN : 1 ≤ Real.log N) (hZ : 0 ≤ Z)
    (hs : rad l ≤ obsR) (hr : ∀ j ∈ Finset.Ico i k, obsR / rad j ≤ N^Z)
    (hg : 0 < γ) (hη : 0 < η) (hκ : η ≤ κ) (hα : η ≤ α) (hγ : η ≤ γ/256)
    (hD : 16 ≤ D) (hD' : η ≤ 1/D) (hK : 0 ≤ K₀)
    (h : d.MotionReadings e i k X H κ γ K₀) (h' : d.MotionRemote e i k X H D α) :
    d.MotionFull e i k l X H κ η Z K₀ := by
  intro u m₀ hm
  let T := motionBoundary φ m
  have ht : 4 ≤ T := le_max_left _ _
  let Y := (1+motionPolynomial N θ Z κ)*d.paperMajor X H l
  let v := Real.exp (-K₀*A)*H
  let w := Real.exp (-(η*(m₀-T)))
  have hb : 0 ≤ motionPolynomial N θ Z κ := by
    have := d.fit.power
    have := zero_lt_one.trans d.fit.positive
    have := packing_nonneg (κ/2)
    unfold motionPolynomial
    positivity
  have hu := (d.charge_nn hl X).trans (d.charge_le_paperMajor hl X hH)
  have hy : d.paperMajor X H l ≤ Y :=
    le_mul_of_one_le_left hu (le_add_of_nonneg_right hb)
  have hy' := hu.trans hy
  have hv : 0 ≤ v := by unfold v; positivity
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have h₀' : 0 ≤ w*Y := mul_nonneg hw hy'
  have ha (δ : ℝ) (hδ : δ ≤ 2) :
      ∑ j ∈ Finset.Ico i k, d.motionHeight X H j (obsR) κ δ ≤ Y :=
    (d.earlier_motion_budget hk hl hH hN hZ hδ hs hr).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hu)
  have hd (hr : η*(m₀-T) ≤ κ*(dist u.1 u.2/obsR)) :
      Bound ((ν₀).restrict ((h₀).safe (obs))) 128 (d.annularEntry e i k X u)
        (d.motionAmount X H κ η Z K₀ m₀ l) := by
    have hz : Real.exp (-κ*(dist u.1 u.2/obsR)) ≤ w := by
      rw [neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg hr)
    refine (h u).1.mono ?_
    have hc := (mul_le_mul_of_nonneg_left (ha 1 (by norm_num)) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hz hy')
    change _ + v ≤ 2*(w*Y+6*v)
    linarith only [hc,hv,h₀']
  have hk' := hη.trans_le hκ
  have he : η*(m₀-T) ≤ η*m₀ := mul_le_mul_of_nonneg_left
    (sub_le_self _ (by linarith only [ht])) hη.le
  constructor
  · intro hx
    exact hd (he.trans (mul_le_mul hκ ((le_div_iff₀ (Real.exp_pos _)).mpr hx) hm hk'.le))
  intro R hR hn
  by_cases hm' : m₀ ≤ T
  · refine ⟨fun _ => 0,measurable_const,?_⟩
    simp only [sub_zero]
    exact hd ((mul_nonpos_of_nonneg_of_nonpos hη.le (sub_nonpos.mpr hm')).trans
      (mul_nonneg hk'.le (div_nonneg dist_nonneg (Real.exp_pos _).le)))
  by_cases hL : D*A ≤ m₀
  · obtain ⟨U,hU,hU'⟩ := h' u m₀ R hL hR l hl
    have hz : Real.exp (-α*m₀) ≤ w := by
      rw [neg_mul]
      exact Real.exp_le_exp.mpr (neg_le_neg (he.trans (mul_le_mul_of_nonneg_right hα hm)))
    exact ⟨U,hU,hU'.mono (mul_le_mul_of_nonneg_left
      ((mul_le_mul hz hy hu hw).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hv)))
      (by norm_num))⟩
  have hm' := (lt_of_not_ge hm').le
  obtain ⟨U,hU,hU'⟩ := (h u).2 m₀ R (ht.trans hm') ((le_max_right _ _).trans hm') hR (hn hm')
  have ht' : η*D ≤ 1 := (le_div_iff₀ (by linarith only [hD] : 0 < D)).mp hD'
  have hz : Real.exp (-(motionGap γ K₀ A (m₀/2)/2)) ≤ w := by
    refine Real.exp_le_exp.mpr (neg_le_neg (he.trans ?_))
    rw [motion_gap_eq hg,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact le_min (by linarith only [mul_le_mul_of_nonneg_right hγ hm])
      (by linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hL) hη.le,
        mul_le_mul_of_nonneg_right ht' s.pos.le,mul_nonneg hK s.pos.le])
  exact ⟨U,hU,hU'.mono (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left (ha 2 le_rfl) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hz hy')) le_rfl) (by norm_num))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary