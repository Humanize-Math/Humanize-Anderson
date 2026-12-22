import PaperAlignment.VaryEndpointRouteStamp

/-! A choice of the whole path, rather than a fresh representative at
each index. Both vertices of a strip refer to the same walk and mass. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteSyncFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}

def RouteDirect (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {β : ℝ} {q : Plan β} (m : Method q.setup) (B : ℝ) (b : MassBox φ) (k : ℕ)
    (J A H : ℝ) (r : Rules) (x : ℕ → VaryEndpoint.Frame) (c : ℕ → ℝ)
    (Z : ℕ → ℕ → Record.Box) : Prop :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∃ p : Walk W m B (x n) b k,
    p.Control J A H r ∧ k ≤ j ∧ j+1 < (x n).i.last ∧ (p.plan A).Safe (c n) ∧
    (Z n j).point j 2 (by norm_num) = p.routePoint (c n) j ∧
    (Z n (j+1)).point (j+1) 2 (by norm_num) = p.routePoint (c n) (j+1)

def RouteSync (v : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} (m : Method s.setup)
    (B : ℝ) (b : MassBox φ) (k : ℕ)
    (J A H : ℝ) (r : Rules) (x : ℕ → VaryEndpoint.Frame) (c : ℕ → ℝ)
    (Z : ℕ → ℕ → Record.Box) : Prop :=
  ∀ᶠ n in atTop, ∃ p : Walk W m B (x n) b k,
    p.Control J A H r ∧ (p.plan A).Safe (c n) ∧ Z n = p.routeStamp v d (c n)

variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {Z : ℕ → ℕ → Record.Box}

theorem RouteSync.direct
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (h : RouteSync v φ W d m B b k J A H r x c Z) :
    RouteDirect φ W m B b k J A H r x c Z := by
  filter_upwards [eventually_ge_atTop k] with j hj
  filter_upwards [h,(MatrixStart.last hw).eventually (eventually_gt_atTop (j+1))] with n
    ⟨p,hp,hs,hZ⟩ hl
  refine ⟨p,hp,hj,hl,hs,?_⟩
  rw [hZ]
  exact ⟨p.routeStamp_point _ _,p.routeStamp_point _ _⟩

theorem RouteSync.approx
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hα : 0 < α) (hα' : 20*α ≤ 1) (hl : LensWindow W φ m B J b.B α r)
    (h : RouteSync v φ W d m B b k J A H r x c Z) :
    ∃ C : ℝ, 0 < C ∧ RouteApprox φ W x c Z α r C := by
  obtain ⟨C,hC,hL⟩ := hl
  refine ⟨2*(C+33*r.K),by linarith only [hC,r.size],?_⟩
  filter_upwards [Walk.shadow_vertex hα hα' hC hL,eventually_ge_atTop k] with j hj hk
  filter_upwards [h,hw.width b,(MatrixStart.last hw).eventually (eventually_gt_atTop j)]
    with n ⟨p,hp,hs,hZ⟩ hi hl
  rw [hZ]
  dsimp only
  rw [p.routeStamp_point,p.routeStamp_law hl]
  exact ⟨hp.route_tuned hk hl hs,hj p hp hk hl _ hs ((x n).inside (hi _ hs.1))⟩

theorem route_sync (v : Chart) (d : LocalPlan (v.rate/2)) {s : Plan d.s.β}
    {m : Method s.setup}
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hw₁ : FourierForm.Bounded w) (hw₂ : FourierForm.flip w = w) (hε : 0 < ε)
    (htest : ∀ᶠ n in atTop, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w)
    (hα : 0 < α) (hα' : 20*α ≤ 1) (hJ : b.M < J) (hwide : Outer.threshold φ + 1 ≤ b.M)
    (hl : LensWindow W φ m B J b.B α r)
    (hr : ∀ᶠ N in atTop, ReadOn W φ m B J b.B A H N r w (ε/2))
    (h : ∀ᶠ k in atTop, ∀ᶠ n in atTop, ∃ p : Walk W m B (x n) b k, p.Control J A H r) :
    ∀ᶠ k in atTop, ∃ Z : ℕ → ℕ → Record.Box, RouteSync v φ W d m B b k J A H r x c Z := by
  classical
  filter_upwards [h,meter_survival hw hw₁ hw₂ hε hα hα' hJ hwide hl hr] with k hk hs
  have hex : ∀ n : ℕ, ∃ z : ℕ → Record.Box,
      (∃ p : Walk W m B (x n) b k, p.Control J A H r ∧ (p.plan A).Safe (c n)) →
      ∃ p : Walk W m B (x n) b k, p.Control J A H r ∧ (p.plan A).Safe (c n) ∧
        z = p.routeStamp v d (c n) := by
    intro n
    by_cases hn : ∃ p : Walk W m B (x n) b k, p.Control J A H r ∧ (p.plan A).Safe (c n)
    · obtain ⟨p,hp,hh⟩ := hn
      exact ⟨p.routeStamp v d (c n),fun _ => ⟨p,hp,hh,rfl⟩⟩
    exact ⟨fun _ => Record.Box.origin,fun h => False.elim (hn h)⟩
  choose Z hZ using hex
  refine ⟨Z,?_⟩
  filter_upwards [hk,hs,htest] with n ⟨p,hp⟩ hs ht
  exact hZ n ⟨p,hp,hs p hp _ ht⟩

end Critical.Shield.Method.Vary.MatrixStart
