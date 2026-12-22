import Critical.TransitArcWaveEnergy

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcPlaneL1Inst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open Tangent LinearFlow LinearFlow.Meter TwoLoop.Physical Strip Alarm.OffBall
local notation "t₀" => radiusTime y
local notation "m₀" => refSum (radiusTime y) 0 (0:Grid 4)
variable {n : ℕ}


open TwoLoop.Return
variable {k : Grid 4} {t : ℝ}


local notation "E₀" => UnitTorusL2

variable {R : ℝ} {a : UnitTorus}




theorem column_mean_cost {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {F G : Z → ℝ} {a c D E H : ℝ} (hf : Measurable F) (hg : Measurable G)
    (hp : ∀ z, F z ∈ Icc 0 H) (hp' : ∀ z, G z ∈ Icc 0 H)
    (hd : ∀ z, |G z - F z| ≤ D) (ha : 0 ≤ a)
    (he : μ.real {z | a < |F z - ∫ b, F b ∂μ|} ≤ E)
    (hc : D + a + E*H ≤ c) :
    (∫ b, F b ∂μ) ∈ Icc 0 H ∧ Integrable (fun z => |G z - ∫ b, F b ∂μ|) μ ∧
      (∫ z, |G z - ∫ b, F b ∂μ| ∂μ) ≤ c := by
  let m := ∫ b, F b ∂μ
  let S := {z | a < |F z - m|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (hf.sub measurable_const).abs
  have hi {X : Z → ℝ} (hm : Measurable X) (hx : ∀ z, X z ∈ Icc 0 H) : Integrable X μ :=
    (integrable_const H).mono' hm.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hx z).1]; exact (hx z).2)
  have hlo : 0 ≤ m := integral_nonneg (fun z => (hp z).1)
  have hhi : m ≤ H := (integral_mono (hi hf hp) (integrable_const H)
    (fun z => (hp z).2)).trans_eq (by simp)
  have hh := hlo.trans hhi
  have h₁ := ((hi hg hp').sub' (integrable_const m)).abs
  have h₂ : Integrable (S.indicator (fun _ => H)) μ := (integrable_const _).indicator hs
  refine ⟨⟨hlo,hhi⟩,h₁,?_⟩
  have hm := integral_mono h₁ ((integrable_const (D+a)).add h₂) (fun z => by
    change |G z - m| ≤ D+a+S.indicator (fun _ => H) z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,abs_le]
      constructor <;> linarith only [hlo,hhi,(hp' z).1,(hp' z).2,ha,
        (abs_nonneg _).trans (hd z)]
    rw [indicator_of_not_mem hz,add_zero]
    exact (abs_sub_le _ (F z) _).trans (add_le_add (hd z) (not_lt.mp hz)))
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_const (D+a)) h₂,integral_const,measureReal_univ_eq_one,
    one_smul,integral_indicator hs,setIntegral_const,smul_eq_mul] at hm
  exact hm.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right he hh)).trans hc)

def columnCeiling (β : ℝ) := (130/(β/2))^2

def columnError (β A y : ℝ) := waveCost β*A^6*Real.exp y +
  2*slotConst (β/2)*A^30*radiusTime y + 4*Real.exp (-(64*A))*columnCeiling β

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem wave_average (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {y : ℝ}
      (p : s.Shot y) (h : s.Room w), A ≤ -w.1 → -A/100 ≤ y → y ≤ -3 →
      ∀ k, lowProbe k →
        let u := ∫ b, p.outputSquare h b ∂ν₀
        u ∈ Icc 0 (columnCeiling β) ∧
        Integrable (fun z => |‖p.fixedColumn h k z‖^2 - u|) ν₀ ∧
          (∫ z, |‖p.fixedColumn h k z‖^2 - u| ∂ν₀) ≤ columnError β A y := by
  filter_upwards [wave_energy W φ m B,output_tail W φ m B]
    with A he ht s w y p h hw hy hy' k hk
  have hs := he p h hw hy hy'
  have hp := slotConst_pos (half_pos q.beta)
  have hh := Mass.pos y
  have hn (k : Grid 4) (hk : lowProbe k) (z) :
      ‖p.fixedColumn h k z‖^2 ∈ Icc 0 (columnCeiling β) :=
    ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (hs k hk z).1 2⟩
  exact column_mean_cost ((p.fixedColumn_meas h 0).norm.pow_const 2)
    ((p.fixedColumn_meas h k).norm.pow_const 2) (hn _ (.inl rfl)) (hn k hk)
    (fun z => (hs k hk z).2) (by positivity) (ht p h hw hy hy') le_rfl

end Gauge.Shot
end Critical.Shield.Method.Vary
