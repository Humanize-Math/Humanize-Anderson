import PaperAlignment.VaryEndpointRouteSync
import PaperAlignment.VaryEndpointRouteAdmit
import PaperAlignment.VaryEndpointRouteRead
import Critical.TransitGateActual

/-! The two consecutive measurements, the cap and the physical charge
are certified simultaneously on the array used for approximation. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEndpointRouteJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {Z : ℕ → ℕ → Record.Box}
  {C H₀ : ℝ} {rates : Contact.Rates} {e : TailRange}

theorem RouteSync.window (h : RouteSync v φ W d m B b k J A H r x c Z)
    (ht : RouteApprox φ W x c Z α r C)
    (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hb : 0 < B) (hd : d.s.β ≤ 10*s.δ)
    (hav : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) 2, Available W φ d s m p B)
    (hL : v.L = 2) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, v.WindowFacts φ W d B s m (Z n) j := by
  have hav' : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) v.L, Available W φ d s m p B := by
    rw [hL]
    exact hav
  have h₀ : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      v.ShortClock (v.point j (Z n j)) ∧ v.ExactAt φ W d B s m j (Z n j) := by
    filter_upwards [ht, Walk.route_short v r H,Walk.route_exact v d hM hb hd hav'] with j hj hs he
    filter_upwards [hj,h] with n hn ⟨p,hp,hz,hZ⟩
    have hh := hs (w:=Z n j) hp.clock hn.1
    refine ⟨hh,?_⟩
    rw [hZ] at hh ⊢
    exact he p _ hh
  obtain ⟨j₀,h₁⟩ := eventually_atTop.mp h₀
  filter_upwards [eventually_ge_atTop j₀] with j hj
  filter_upwards [h₁ j hj,h₁ (j+1) (Nat.le_succ_of_le hj)] with n h hn
  intro l hl hl'
  rcases Nat.eq_or_lt_of_le hl with rfl|hs
  · exact h
  · rw [show l=j+1 by omega]
    exact hn

def RouteJoint (v : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} (m : Method s.setup)
    (B R : ℝ) (Z : ℕ → ℕ → Record.Box) : Prop :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    v.WindowFacts φ W d B s m (Z n) j ∧
    v.Started φ W d B s m ((3/2)*R) (v.point (j+1) (Z n (j+1))) j ∧
    v.LowError φ W d B s m (Z n) j

theorem RouteSync.joint (h : RouteSync v φ W d m B b k J A H r x c Z)
    (ht : RouteApprox φ W x c Z α r C)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hα : 0 < α) (hw₁ : FourierForm.Bounded w) (hε : 0 < ε)
    (htest : ∀ᶠ n in atTop, ε ≤ probeTest ((x n).law φ W (c n)) MatrixProbe.diag w)
    (ha : Walk.ActiveTest W φ m B rates w (ε/2))
    (hprice : rates.height φ (d.s.β/2/2) (Outer.threshold φ+1) ≤ b.B/10)
    (hM : ∀ j, v.M j = d.s.absolute j s.δ) (hL : v.L = 2)
    (hb : 0 < B) (hd : d.s.β ≤ 10*s.δ)
    (hav : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) 2, Available W φ d s m p B)
    (hσ : 0 < v.massRate) (hρ : 8*(2*v.massRate) < r.c)
    (hβ : 8*(2*v.massRate) < d.s.β/120)
    (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hH : H ≤ H₀)
    (hg : ∀ᶠ N in atTop, GateStage W φ m B J b.B A H₀ N r) :
    RouteJoint v φ W d m B b.B Z := by
  have htend : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp (ht.and (Walk.route_active v d hα C hw₁ hε ha))
  have h₁ := h.window ht hM hb hd hav hL
  have hp : 0 < 8*(2*v.massRate) := by positivity
  have hlow := Walk.route_low hL hs data (hg.mono fun _ h => h.window) b.pos.1 hd hβ rfl
  filter_upwards [h₁,hlow,scale_tendsto.eventually hg,scale_tendsto.eventually
    (gate_budget_decay r s.beta hp hρ hβ),eventually_ge_atTop k,eventually_ge_atTop j₀,
    (htend.comp scale_tendsto).eventually (ge_mem_nhds (div_pos s.beta (by norm_num : (0:ℝ)<256))),
    scale_tendsto.eventually (gate_gauges m hd hs)]
    with j hwin hlo hgate hdec hk hj hscale ⟨g⟩
  obtain ⟨hnear,hadmit⟩ := h₀ (j+1) (Nat.le_succ_of_le hj)
  filter_upwards [h,hwin,hnear,htest,(MatrixStart.last hw).eventually (eventually_gt_atTop (j+1))]
    with n ⟨p,hp',hz,hZ⟩ hwin hnear htest hl
  have hclock := (hwin (j+1) (Nat.le_succ _) le_rfl).1
  refine ⟨hwin,?_⟩
  rw [hZ] at hclock hnear ⊢
  have hact := hadmit p (c n) htest hclock hnear.2
  have hheld := hp'.route_held hk hl hz hH hgate hp hβ hdec hact hprice g.canonical
  have hx := (hp'.route_land hk (lt_trans (Nat.lt_succ_self j) hl) hz).2
  rw [p.routeStamp_mark hL hx hscale] at hheld
  exact hlo p _ hclock hheld

end Critical.Shield.Method.Vary.MatrixStart
