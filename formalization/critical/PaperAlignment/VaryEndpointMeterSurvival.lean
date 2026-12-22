import PaperAlignment.VaryEndpointMeterWalk
import PaperAlignment.VaryEndpointMeterProbe
import PaperAlignment.VaryEndpointRoots

/-! Any mass with the chosen positive diagonal test enters the strip.
The stopping threshold may depend on the test and its margin. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyMeterSurvivalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}

theorem meter_survival
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G))
    (hw₁ : FourierForm.Bounded w) (hw₂ : FourierForm.flip w = w) (hε : 0 < ε)
    (hb : 0 < α) (ha : 20*α ≤ 1) (hJ : b.M < J) (hwide : Outer.threshold φ + 1 ≤ b.M)
    (hl : LensWindow W φ m B J b.B α r)
    (hr : ∀ᶠ N in atTop, ReadOn W φ m B J b.B A H N r w (ε/2)) :
    ∀ᶠ k in atTop, ∀ᶠ n in l, ∀ p : Walk W m B (x n) b k, p.Control J A H r →
      ∀ z, ε ≤ probeTest ((x n).law φ W z) MatrixProbe.diag w → (p.plan A).Safe z := by
  filter_upwards [Walk.meter_propagates hw₁ hε hb ha hl hr] with k hk
  filter_upwards [hw.safe b q.beta hJ,hw.length.eventually
    (VaryEndpoint.Frame.exterior_diagonal φ W hw₁ hw₂ hε)] with n hs he
  intro p h z hz
  have hbox : |z-1| < (Outer.threshold φ + 1)*(x n).g^2/(x n).i.ε^2 :=
    lt_of_not_ge (fun h => not_le.mpr (he (x n) rfl z h) hz)
  have ho : |z-1| ≤ b.offset (x n).i := hbox.le.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwide (sq_nonneg _)) (sq_nonneg _))
  have hm : z ∈ Shooting.points (b.ends (x n).i) := by
    change 1-b.offset (x n).i ≤ z ∧ z ≤ 1+b.offset (x n).i
    rw [abs_le] at ho
    constructor <;> linarith only [ho.1,ho.2]
  exact hk p h z hm (hs z hm) hz

theorem meter_roots {c : ι → ℝ}
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G))
    (hw₁ : FourierForm.Bounded w) (hw₂ : FourierForm.flip w = w) (hε : 0 < ε)
    (htest : ∀ᶠ n in l, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w)
    (hb : 0 < α) (ha : 20*α ≤ 1) (hJ : b.M < J) (hwide : Outer.threshold φ + 1 ≤ b.M)
    (hT : 5*b.B ≤ T)
    (hl : LensWindow W φ m B J b.B α r)
    (hr : ∀ᶠ N in atTop, ReadOn W φ m B J b.B A H N r w (ε/2))
    (h : ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (x n) b k, p.Control J A H r) :
    ∃ (D : ℝ) (k : ℕ), ∀ᶠ n in l, Rooted φ W m B J T D α r k (x n) (c n) := by
  have hs := meter_survival hw hw₁ hw₂ hε hb ha hJ hwide hl hr
  obtain ⟨C,hC,hL⟩ := hl
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((Walk.shadow_vertex hb ha hC hL).and (selected_tuned W φ m r B J H))
  obtain ⟨k,hk,hk',hkj⟩ := (h.and (hs.and (eventually_ge_atTop j₀))).exists
  refine ⟨2*(C+33*r.K),k,?_⟩
  filter_upwards [hk,hk',hw.width b,htest] with n hn hs hi ht
  obtain ⟨p,hp⟩ := hn
  have hs' := hs p hp _ ht
  intro j hj hl'
  obtain ⟨hbound,hmark⟩ := h₀ j (hkj.trans hj)
  obtain ⟨w,he,ha',ht⟩ := hmark p hp hT hj hl' (c n) hs'
  refine ⟨w,ha',ht,?_⟩
  rw [he]
  exact hbound p hp hj hl' (c n) hs' ((x n).inside (hi _ hs'.1))

end Critical.Shield.Method.Vary.MatrixStart
