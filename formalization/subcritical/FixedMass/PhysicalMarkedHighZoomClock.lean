import FixedMass.PhysicalOrdinaryHighZoomClock
import FixedMass.PhysicalOrdinaryHighZoomStop
import FixedMass.PhysicalRareStartModeSubsequence
import FixedMass.RareRayleighSharedSubsequence

/-! The selected observation uses the geometric clock at the left side
of the actual activation jump. The chosen earlier radii belong to the
same schedule. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

def physicalMarkedObservationTime (a : ℝ) (i : ℕ) : ℝ :=
  ((i+1:ℕ):ℝ)*Real.log a

structure PhysicalMarkedHighZoomClock (c a α : ℝ) (ε : ℕ → ℝ)
    {N : ℕ → ℕ} (q : ∀ n, Fin (N n) → ScreeningRadius) (focus : ∀ n, Fin (N n)) where
  θ : ℕ → ℕ
  strictMono : StrictMono θ
  scales : RareRayleighScales
  b : ℝ
  b_mem : b ∈ Icc a⁻¹ 1
  stepHead : ℕ → ∀ n, Fin (focus (θ n)).val
  mode : Bool
  radius_eq : ∀ n, (scales.L n)⁻¹ = c*ε (θ n)*Real.exp (physicalMarkedObservationTime a (focus (θ n)).val)
  radius_initial : ∀ n, scales.τ 0 n = ((scales.L n)⁻¹)^2
  radius_at_cut : ∀ j n,
    Real.sqrt (scales.τ j n) = c*ε (θ n)*Real.exp
      (if j=0 then physicalMarkedObservationTime a (focus (θ n)).val
        else (((focus (θ n)).val-j:ℕ):ℝ)*Real.log a)
  cutoff_at_cut : ∀ j n,
    scales.τ j n = cutoffTime (c*ε (θ n))
      (if j=0 then physicalMarkedObservationTime a (focus (θ n)).val
        else (((focus (θ n)).val-j:ℕ):ℝ)*Real.log a)
  radius_le : ∀ j n, Real.sqrt (scales.τ j n) ≤ (scales.L n)⁻¹
  stop_mem : ∀ j n,
    let cut := (focus (θ n)).val-j
    let T := physicalMarkedObservationTime a (focus (θ n)).val
    (if j=0 then T else (cut:ℝ)*Real.log a) ∈ Icc ((cut:ℝ)*Real.log a)
      (if cut=(focus (θ n)).val then T else ((cut+1:ℕ):ℝ)*Real.log a)
  ratio_bounds : ∀ j, b*(a⁻¹)^j ≤ scales.η j ∧ scales.η j ≤ (a⁻¹)^j
  ratio_adjacent : ∀ j, scales.η (j+1) ≤ scales.η j ∧ scales.η j ≤ a^2*scales.η (j+1)
  heat_cut : α*a^4 ≤ 1 → ∀ j, α*(scales.η j)^2 ≤ (scales.η (j+1))^2
  step_adjacent : ∀ j, ∀ᶠ n in atTop,
    (focus (θ n)).val-j = (stepHead j n).val+1 ∧ (focus (θ n)).val-(j+1) = (stepHead j n).val
  step_limit : ∀ j, Tendsto (fun n ↦
    (q (θ n) (Fin.castLE (focus (θ n)).isLt.le (stepHead j n))).radius/(scales.L n)⁻¹)
    atTop (𝓝 (b*(a⁻¹)^j))
  start_mem : ∀ n,
    let T := physicalMarkedObservationTime a (focus (θ n)).val
    let start := max 0 (T-20*Real.log (logCutoff (ε (θ n))))
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let head := screeningClockPrefixIndex t (focus (θ n)).val start
    0 ≤ start ∧ start ≤ T ∧ head<(focus (θ n)).val ∧
      t head ≤ start ∧ start<t (head+1)
  start_mode :
    let T (n : ℕ) := physicalMarkedObservationTime a (focus (θ n)).val
    let L (n : ℕ) := logCutoff (ε (θ n))
    let start (n : ℕ) := max 0 (T n-20*Real.log (L n))
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let head (n : ℕ) := screeningClockPrefixIndex t (focus (θ n)).val (start n)
    if mode then ∀ n, 0 ≤ T n-20*Real.log (L n) ∧ start n=T n-20*Real.log (L n) ∧
      c*ε (θ n)*Real.exp (start n) = (L n)^(-(20:ℝ))*(c*ε (θ n)*Real.exp (T n))
    else ∀ n, start n=0 ∧ head n=0

namespace PhysicalMarkedHighZoomClock

variable {c a α : ℝ} {ε : ℕ → ℝ} {N : ℕ → ℕ} {q : ∀ n, Fin (N n) → ScreeningRadius}
    {focus : ∀ n, Fin (N n)}

def qHead (f : PhysicalMarkedHighZoomClock c a α ε q focus) (n : ℕ) :
    Fin (focus (f.θ n)).val → ScreeningRadius :=
  q (f.θ n) ∘ Fin.castLE (focus (f.θ n)).isLt.le

def stepFull (f : PhysicalMarkedHighZoomClock c a α ε q focus) (j n : ℕ) : Fin (N (f.θ n)) :=
  Fin.castLE (focus (f.θ n)).isLt.le (f.stepHead j n)

def T (f : PhysicalMarkedHighZoomClock c a α ε q focus) (n : ℕ) : ℝ :=
  physicalMarkedObservationTime a (focus (f.θ n)).val

def cut (f : PhysicalMarkedHighZoomClock c a α ε q focus) (j n : ℕ) : ℕ :=
  (focus (f.θ n)).val-j

def stop (f : PhysicalMarkedHighZoomClock c a α ε q focus) (j n : ℕ) : ℝ :=
  if j=0 then f.T n else (f.cut j n:ℝ)*Real.log a

def start (f : PhysicalMarkedHighZoomClock c a α ε q focus) (n : ℕ) : ℝ :=
  max 0 (f.T n-20*Real.log (logCutoff (ε (f.θ n))))

def headStart (f : PhysicalMarkedHighZoomClock c a α ε q focus) (n : ℕ) : ℕ :=
  screeningClockPrefixIndex (fun j : ℕ ↦ (j:ℝ)*Real.log a) (focus (f.θ n)).val (f.start n)

theorem headStart_lt (f : PhysicalMarkedHighZoomClock c a α ε q focus) (n : ℕ) :
    f.headStart n < (focus (f.θ n)).val := (f.start_mem n).2.2.1

theorem stepFull_lt_focus (f : PhysicalMarkedHighZoomClock c a α ε q focus) (j n : ℕ) :
    (f.stepFull j n).val < (focus (f.θ n)).val := (f.stepHead j n).isLt

theorem period_eq (f : PhysicalMarkedHighZoomClock c a α ε q focus) (n : ℕ) :
    f.scales.L n = (c*ε (f.θ n)*Real.exp (f.T n))⁻¹ := by
  have h := congrArg Inv.inv (f.radius_eq n)
  simpa only [inv_inv] using h

theorem relativeRadius_stop_lim (f : PhysicalMarkedHighZoomClock c a α ε q focus) (j : ℕ) :
    Tendsto (fun n ↦ (c*ε (f.θ n)*Real.exp (f.stop j n))/(c*ε (f.θ n)*Real.exp (f.T n)))
      atTop (𝓝 (f.scales.η j)) :=
  (f.scales.relativeRadius_lim j).congr fun n ↦ by
    rw [f.radius_at_cut j n,f.radius_eq n]
    rfl

theorem stop_clock_inputs (f : PhysicalMarkedHighZoomClock c a α ε q focus) {barη : ℝ}
    (ha : 1 < a) (hBar : barη ≤ 1) :
    let t (j : ℕ) := (j:ℝ)*Real.log a
    (∀ j n, 0 ≤ f.stop j n ∧ f.stop j n ≤ f.T n) ∧
    ∀ j, f.scales.η j < barη → ∀ n, f.cut j n < (focus (f.θ n)).val ∧
      t (f.cut j n) ≤ f.stop j n ∧ f.stop j n ≤ t (f.cut j n+1) ∧ f.stop j n ≤ f.T n := by
  intro t
  exact f.scales.ordinary_highZoom_clock_inputs ha hBar (fun n ↦ (focus (f.θ n)).val) f.T
    (fun n ↦ (Nat.zero_le (f.stepHead 0 n).val).trans_lt (f.stepHead 0 n).isLt)
    (fun n ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ (focus (f.θ n)).val))
      (Real.log_pos ha).le) f.radius_initial

end PhysicalMarkedHighZoomClock

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_highZoom_clock_of_reached_windows
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {m α δ a B H rate rareRate A z₁ c : ℝ}
    (hm : 0 < m) (hα : 0 < α) (ha : 1 < a) (hc : 0 < c)
    (ε noiseReach zFloor : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hCutoff : Tendsto ε atTop cutoffFilter)
    (U₀ : ℕ → ScreeningPotentialSection Ω) {N : ℕ → ℕ}
    (q : ∀ n, Fin (N n) → ScreeningRadius) (focus : ∀ n, Fin (N n)) :
    let T (n : ℕ) := physicalMarkedObservationTime a (focus n).val
    (∀ᶠ n in atTop, PhysicalOrdinaryReachedWindow P hm (mul_pos hc (hε n)) hα (logCutoff (ε n)) δ a B H
      (noiseReach n) rate rareRate A (zFloor n) z₁ (T n) (U₀ n) (q n ∘ Fin.castLE (focus n).isLt.le) ∧
      c*ε n*Real.exp (T n) ≤ terminalPhysicalRadius (ε n)) →
    Tendsto (fun n ↦ ε n/(c*ε n*Real.exp (T n))) atTop (𝓝 (0:ℝ)) →
    ∃ f : PhysicalMarkedHighZoomClock c a α ε q focus,
      ∀ n, PhysicalOrdinaryReachedWindow P hm (mul_pos hc (hε (f.θ n))) hα (logCutoff (ε (f.θ n))) δ a B H
        (noiseReach (f.θ n)) rate rareRate A (zFloor (f.θ n)) z₁ (f.T n) (U₀ (f.θ n)) (f.qHead n) := by
  intro T hWindow hRatio
  let L (n : ℕ) := logCutoff (ε n)
  let r₀ (n : ℕ) := c*ε n
  let qHead (n : ℕ) := q n ∘ Fin.castLE (focus n).isLt.le
  obtain ⟨θ₀,d₀,b,step₀,hθ₀,hb,hR₀,hτ₀,hRadius₀,hTime₀,hLe₀,hStop₀,hGeom,hMono,hStepRatio,hAdj₀,hStepLim₀,hWin₀⟩ :=
    exists_physicalOrdinary_highZoom_scales_of_eventually_reached_windows hm hα ha hc ε
      noiseReach L zFloor T hε hCutoff U₀ qHead hWindow hRatio
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  obtain ⟨θ₁,mode,hθ₁,hStart,hMode⟩ := exists_physicalRare_start_mode_subsequence ha (L ∘ θ₀) (r₀ ∘ θ₀)
    (T ∘ θ₀) (fun n ↦ (focus (θ₀ n)).val) (hL.comp hθ₀.tendsto_atTop)
    (fun n ↦ mul_pos hc (hε (θ₀ n)))
    (fun n ↦ (Nat.zero_le (step₀ 0 n).val).trans_lt (step₀ 0 n).isLt)
    (fun n ↦ (hWin₀ n).clock_lower) (fun n ↦ (hWin₀ n).clock_upper)
  refine ⟨{
    θ := θ₀ ∘ θ₁
    strictMono := hθ₀.comp hθ₁
    scales := d₀.subsequence θ₁ hθ₁
    b := b
    b_mem := hb
    stepHead := fun j n ↦ step₀ j (θ₁ n)
    mode := mode
    radius_eq := fun n ↦ hR₀ (θ₁ n)
    radius_initial := fun n ↦ hτ₀ (θ₁ n)
    radius_at_cut := fun j n ↦ hRadius₀ j (θ₁ n)
    cutoff_at_cut := fun j n ↦ hTime₀ j (θ₁ n)
    radius_le := fun j n ↦ hLe₀ j (θ₁ n)
    stop_mem := fun j n ↦ hStop₀ j (θ₁ n)
    ratio_bounds := hGeom
    ratio_adjacent := hMono
    heat_cut := hStepRatio
    step_adjacent := fun j ↦ hθ₁.tendsto_atTop.eventually (hAdj₀ j)
    step_limit := fun j ↦ (hStepLim₀ j).comp hθ₁.tendsto_atTop
    start_mem := hStart
    start_mode := hMode
  },fun n ↦ hWin₀ (θ₁ n)⟩

end FixedMass

