import PaperAlignment.VaryEndpointRouteArm
import PaperAlignment.VaryEndpointRouteDelta

/-! One signed difference estimate covering both the final cut and every interior edge. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance varyEndpointRouteStepsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2500000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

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


variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {ν : Law}
  {t : Batch.Transit} {rates : Contact.Rates} {e : TailRange}


open Trajectory.Body.Link Batch

variable {κ : ℝ} {ν' : Law} {c' : ℕ → ℝ} {Z Z' : ℕ → ℕ → Record.Box}

theorem duo_steps_of_fast [StandardBorelSpace Ω] [Nonempty Ω]
    (hT : TalentiSharpSobolev4)
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    (hν' : Tendsto (fun n => (x n).law φ W (c' n)) atTop (𝓝 ν')) (hpos' : 0 < Critical.score ν')
    (o : DuoData φ W u d s m B b J A r t rates e)
    (hL : v.L = 2) (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hσ : v.massRate = t.σ) (hα : 0 < v.rate) (hη : 0 < v.η)
    (hseg : ∀ᶠ j in atTop, v.EndSegments φ W d B s m J (4*(2*b.B)) j)
    (hd : ∀ᶠ j in atTop, ∀ {w y : Record.Box},
      v.ShortClock (v.point (j+1) w) → v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) w) j →
      v.ShortClock (v.point (j+1) y) → v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) y) j →
      Ends (d.s.β/2) (8*r.accumulated) (j+1) w y → FastClose κ (j+1) w y →
      ∃ x, v.JointChoice φ W d B s m J (4*(2*b.B)) j w y x)
    (hfast : ∀ᶠ j in atTop, ∀ {f k} {p : Walk W m B f b k}, p.Control J A (|u|+1) r →
      ∀ {a a'}, (p.plan A).Safe a → (p.plan A).Safe a' → k ≤ j → j < f.i.last →
      FastClose κ j (p.routeStamp v d a j) (p.routeStamp v d a' j))
    (htop : ∀ᶠ j in atTop, ∀ {f k} {p : Walk W m B f b k} (h : p.Control J A (|u|+1) r),
      ∀ {a a'}, (p.plan A).Safe a → (p.plan A).Safe a' → j ≤ f.i.last →
      FastClose κ f.i.last (h.topStamp v d a) (h.topStamp v d a'))
    (hD : Duo v φ W d m B b k J A (|u|+1) r x c c' Z Z') :
    DuoSteps v x c c' Z Z' := by
  have hp : 0 < v.massRate := hσ.symm ▸ t.decay
  refine ⟨8,v.η,v.massRate,by norm_num,hη,hp,?_⟩
  have hn := narrow_eventually r s.beta (by linarith only [o.beta]) (|u|+1)
  obtain ⟨j₀,h₀⟩ := eventually_atTop.mp ((duo_delta hη hp hseg hd).and
    (hfast.and (scale_tendsto.eventually hn)))
  filter_upwards [duo_arm hT hw hν hpos o hL hM hσ hα,duo_arm hT hw hν' hpos' o hL hM hσ hα,
    htop,eventually_ge_atTop j₀,eventually_ge_atTop k] with j hj hj' htop hj₀ hk
  filter_upwards [hD,hj,hj',Walk.duo_apex o hL hM hσ hη hseg hw,(first_time hw).eventually hn]
    with n ⟨p,h,hc,hc',hZ,hZ'⟩ h₁ h₂ hap hnar
  obtain ⟨ha,hread⟩ := h₁ h hc
  obtain ⟨ha',hread'⟩ := h₂ h hc'
  intro l hl hlast
  have hlk := hk.trans hl
  obtain ⟨hs,hcost⟩ := (h₀ l (hj₀.trans hl)).1
  obtain ⟨hlo,hhi⟩ := hread l hl hlk
  obtain ⟨hlo',hhi'⟩ := hread' l hl hlk
  unfold duoV
  rw [hZ,hZ',if_pos hlast]
  rcases Nat.eq_or_lt_of_le hlast with he|he
  · change l+1 = (x n).i.last at he
    rw [if_neg (not_lt.mpr he.ge)]
    have hends := h.top_ends (v:=v) (d:=d) hc hc' hnar
    have hfast := htop h hc hc' (hl.trans hlast.le)
    have hcap := hap h hc hc' ha ha'
    rw [← he] at hends hfast hcap
    exact (hcost (hhi he) (hhi' he) hends hfast).cap hη hp hs hcap
  change l+1 < (x n).i.last at he
  rw [if_pos he]
  obtain ⟨hf,hnar'⟩ := (h₀ (l+1) (Nat.le_succ_of_le (hj₀.trans hl))).2
  have hends := h.route_ends (v:=v) (d:=d) (Nat.le_succ_of_le hlk) he hc hc' hnar'
  exact (hcost (hlo he) (hlo' he) hends (hf h hc hc' (Nat.le_succ_of_le hlk) he)).weaken

end Critical.Shield.Method.Vary.MatrixStart
