import PaperAlignment.VaryLayerAllowed

/-! A positive bounded probe keeps the launch and all dyadic records on
the same successful physical walk. Keeping the launch record is essential
to control the Fourier modes beyond the last dyadic scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyLayerRootFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem layer_roots {c : ι → ℝ}
    (hw : VaryEndpoint.Window l u (fun n => (x n).i) (fun n => (x n).G))
    (hw₁ : FourierForm.Bounded w) (hw₂ : FourierForm.flip w = w) (hε : 0 < ε)
    (htest : ∀ᶠ n in l, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w)
    (hb : 0 < α) (ha : 20*α ≤ 1) (hJ : b.M < J) (hwide : Outer.threshold φ + 1 ≤ b.M)
    (hT : 5*b.B < T)
    (hl : LensWindow W φ m B J b.B α r)
    (hr : ∀ᶠ N in atTop, ReadOn W φ m B J b.B A H N r w (ε/2))
    (h : ∀ᶠ k in atTop, ∀ᶠ n in l, ∃ p : Walk W m B (x n) b k, p.Control J A H r) :
    ∃ (D : ℝ) (k : ℕ), ∀ᶠ n in l,
      (∃ p₀ : Record.Point (x n).i.length 2, Allowed W φ m B J T (x n).i.length p₀ ∧
        p₀.law φ (Seed.copy W 0) = (x n).law φ W (c n)) ∧
      Rooted φ W m B J T D α r k (x n) (c n) := by
  have hs := meter_survival hw hw₁ hw₂ hε hb ha hJ hwide hl hr
  obtain ⟨C,hC,hL⟩ := hl
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp
    ((Walk.shadow_vertex hb ha hC hL).and (selected_tuned W φ m r B J H))
  obtain ⟨k,hk,hk',hkj⟩ := (h.and (hs.and (eventually_ge_atTop j₀))).exists
  refine ⟨2*(C+33*r.K),k,?_⟩
  filter_upwards [hk,hk',hw.width b,htest,
    hw.length.eventually (initial_allowed m r W φ B J H)] with n hn hs hi ht hstart
  obtain ⟨p,hp⟩ := hn
  have hs' := hs p hp _ ht
  refine ⟨hstart p hp hT rfl _ hs',?_⟩
  intro j hj hl'
  obtain ⟨hbound,hmark⟩ := h₀ j (hkj.trans hj)
  obtain ⟨w,he,ha',ht⟩ := hmark p hp hT.le hj hl' (c n) hs'
  refine ⟨w,ha',ht,?_⟩
  rw [he]
  exact hbound p hp hj hl' (c n) hs' ((x n).inside (hi _ hs'.1))

end Critical.Shield.Method.Vary.MatrixStart
