import PaperAlignment.VaryLayerRoot
import PaperAlignment.VaryLayerOrders

/-! Spectral estimates from the actual insertion chains. At the top the
true length L is in [N,2N), so the trace exponent is enlarged by two.
Earlier records are already at their nominal dyadic lengths. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance layerBandFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D' : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}
open VaryEndpoint (LayerBounds)
open Bands

theorem layer_bounds
    {x : ℕ → VaryEndpoint.Frame} {u t α D : ℝ} {c : ℕ → ℝ}
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hsmall : 4*(12*β) < 2*t*(α/64)) (hα : 0 < α) (hβ : β ≤ α/2)
    (hlayers : ∀ᶠ N in atTop, ∀ p : Record.Point N 2, Allowed W φ m B J A N p →
      Nonempty (p.Layers φ (Seed.copy W 0) q.setup.C β))
    (h : ∀ᶠ n in atTop,
      (∃ p₀ : Record.Point (x n).i.length 2, Allowed W φ m B J A (x n).i.length p₀ ∧
        p₀.law φ (Seed.copy W 0) = (x n).law φ W (c n)) ∧
      Rooted φ W m B J A D α r k (x n) (c n)) :
    Nonempty (LayerBounds (fun n => (x n).law φ W (c n)) t (fun n => (x n).i.last)) := by
  let C := q.setup.C
  let M := max (max D 2) (max (4+3*C*Real.exp 2+C) (3*C+2*Wegner.constant*C))
  have hD : D ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM : 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hm : 0 ≤ M := by linarith only [hM]
  have hB : 4+3*C*Real.exp 2+C ≤ M ∧ 3*C+2*Wegner.constant*C ≤ M :=
    ⟨(le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _)⟩
  have hp := q.beta
  have hs : ∀ᶠ N in atTop, ∀ p : Record.Point N 2, Allowed W φ m B J A N p →
      (p.law φ (Seed.copy W 0) : Measure Fourier).real {y | ¬HS M (6*β) N y} ≤
        M*Real.exp (-β*N) := by
    filter_upwards [hlayers,Record.projected φ (Seed.copy W 0) 2 q.setup.large hp hp
      (show 5*β+β ≤ 6*β by linarith) hB,eventually_ge_atTop (0:ℝ)] with N hL hP hN
    intro p ha
    exact (hP p (hL p ha).some.stages).some.interpolated.traceData.rare hN (by positivity)
  have hcut (L N : ℝ) (h₁ : N ≤ L) (h₂ : L ≤ 2*N) (p : Record.Point L 2)
      (hs' : ∀ p : Record.Point L 2, Allowed W φ m B J A L p →
        (p.law φ (Seed.copy W 0) : Measure Fourier).real {y | ¬HS M (6*β) L y} ≤ M*Real.exp (-β*L))
      (ha : Allowed W φ m B J A L p) :
      (p.law φ (Seed.copy W 0) : Measure Fourier).real {y | ¬HS M (12*β) N y} ≤
        M*Real.exp (-β*N) := by
    refine (measureReal_mono ?_).trans ((hs' p ha).trans ?_)
    · intro y hy hv
      apply hy
      intro s hs
      refine (hv s hs).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hm)
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₂ hp.le])
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h₁ (neg_nonpos.mpr hp.le))) hm
  refine ⟨⟨α/64,12*β,β,α,M,by positivity,by positivity,hp,hM,hsmall,
    by linarith only [hβ],?_,?_⟩⟩
  · filter_upwards [h,hw.length.eventually hs,
      hw.length.eventually (eventually_ge_atTop (1:ℝ))] with n ⟨⟨p,hp',he⟩,_⟩ hN hL
    obtain ⟨hl,hu⟩ := (x n).i.dyadic hL
    rw [← he]
    exact hcut _ _ hl hu.le p hN hp'
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (scale_tendsto.eventually hs)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j₀] with j hj hj₀
  filter_upwards [h] with n hn
  intro l hl
  obtain ⟨hjl,hlt⟩ := Finset.mem_Ico.mp hl
  obtain ⟨w,ha,_,hd⟩ := hn.2 l (hj.trans hjl) hlt
  let p := w.point l 2 (by norm_num)
  refine ⟨p.law φ (Seed.copy W 0),?_,hcut _ _ le_rfl (by linarith only [scale_pos l])
    p (h₀ l (hj₀.trans hjl)) ha⟩
  rw [copied_law]
  exact hd.trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)

end Critical.Shield.Method.Vary.MatrixStart
