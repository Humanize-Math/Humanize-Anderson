import Critical.TransitArcMassCut

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcMassSegmentInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time


variable {d u₀ u₁ : ℝ}

theorem price_piece
    (h₀ : Record.Box.clock j p' = Link.time j p z u₀ ∧ p'.coordinates = matrix p z u₀)
    (h₁ : Record.Box.clock j z' = Link.time j p z u₁ ∧ z'.coordinates = matrix p z u₁) :
    Secant.weight (scale j) (firstChange j p' z') (secondChange p' z') =
      |u₁-u₀| * Secant.weight (scale j) (firstChange j p z) (secondChange p z) ∧
    naturalSize j p' z' = |u₁-u₀| * naturalSize j p z := by
  have he : firstChange j p' z' = (u₁-u₀)*firstChange j p z := by
    rw [firstChange,h₁.1,h₀.1,Link.time,Link.time,add_sub_add_left_eq_sub,← sub_mul]
    rfl
  have hf : secondChange p' z' = (u₁-u₀) • secondChange p z := by
    rw [secondChange,h₁.2,h₀.2,matrix,matrix,add_sub_add_left_eq_sub,← sub_smul]
    rfl
  simp only [naturalSize,Secant.weight,he,hf,abs_mul,norm_smul,Real.norm_eq_abs]
  constructor <;> ring

theorem ShortMass.local_bound (h : v.ShortMass D₀ R T κ C)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j)) (ht : 0 < T)
    (hc : ∃ H : ℝ≥0, LipschitzWith H c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T) ∧
      MeanPath.Interior (v.sample (curve j p z (t,c t))) P R 0)
    (hu : u₀ ∈ Icc (0:ℝ) 1) (hv : u₁ ∈ Icc (0:ℝ) 1)
    (ha : |u₁-u₀| * Secant.weight (scale j) (firstChange j p z) (secondChange p z) ≤
      Real.exp (-(3*κ)*scale j)) :
    massWeight (scale j) * |c u₁-c u₀| ≤ C*(|u₁-u₀| * naturalSize j p z) := by
  have hb : β ≤ 1 := by linarith only [q.short]
  have hi (t : ℝ) (hh : t ∈ Icc (0:ℝ) 1) :=
    cutNode_read e w hb hh (c:=c) (e.safe w hb ht (lt_add_one T) (t,c t)
      ⟨hh,Ioo_subset_Icc_self (hd _ hh).1⟩).toInside
  have hu' := hi _ hu
  have hv' := hi _ hv
  have he : Ends β D₀ j (cutNode j p z c u₀) (cutNode j p z c u₁) :=
    ⟨by rw [hu'.1]; exact e.time_close hu,by rw [hv'.1]; exact e.time_close hv,
      by rw [hu'.2]; exact e.matrix_close hu,by rw [hv'.2]; exact e.matrix_close hv⟩
  obtain ⟨h₁,h₂⟩ := price_piece hu' hv'
  obtain ⟨K,hK⟩ := hc
  obtain ⟨L,hL⟩ := piece_lip u₀ u₁
  have hb' (t : ℝ) (hh : t ∈ Icc (0:ℝ) 1) := hd _ (piece_mem hu hv hh)
  have he' := h he (h₁.trans_le ha) ⟨_,hK.comp hL⟩ (fun t ht =>
    ⟨(hb' _ ht).1,by rw [piece_curve hu' hv']; exact (hb' _ ht).2⟩)
  have hx : piece u₀ u₁ 1 = u₁ := by unfold piece; ring
  simpa only [h₂,Function.comp_apply,hx,show piece u₀ u₁ 0 = u₀ by simp [piece]] using he'

end Gauge
end Critical.Shield.Method.Vary
