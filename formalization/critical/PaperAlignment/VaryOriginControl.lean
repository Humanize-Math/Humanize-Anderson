import PaperAlignment.VaryEndpointRouteResult

/-! Simultaneous survival of any prescribed finite list of masses
can be tested on a single choice of a moving path. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyOriginControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {ν : Law} [StandardBorelSpace Ω] [Nonempty Ω]

theorem route_universal (v : Chart) (d : LocalPlan (v.rate/2))
    {s : Plan d.s.β} {m : Method s.setup}
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    (hα : 0 < α) (hα' : 20*α ≤ 1) (hu : d.s.β ≤ 1/100000000)
    (hd : d.s.β ≤ 10*s.δ) (hδ : s.δ ≤ d.s.β) (hh : 103 < m.H)
    (g : Alarm.Family m) (hready : m.ReadyBasis φ (2+1) B)
    (hT : TalentiSharpSobolev4)
    (hfixed : FixedRange φ W d 2 B)
    (hexit : ExitRange φ W (d.s.β/2/2) B)
    (hquart : ∀ J : ℝ, ∃ e : TailRange, PeelControl W φ s.half.half m.half.half 2 B J rates e ∧
      ∀ K : ℝ, 1 < (d.s.β/2/2/6)^(1/4:ℝ)*K →
        PrefixMode W φ s.half.half m.half.half 2 B J K rates)
    (hscan : Outer.threshold φ + 1 ≤ b.M ∧ Batch.ScanSize φ d.s.β rates b.B)
    (hJ : b.M < J) (hA : 6*b.B ≤ A)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hl : LensWindow W φ m B J b.B α r)
    (hg : ∀ᶠ N in atTop, GateStage W φ m B J b.B A (4+2*|u|) N r)
    (hL : v.L = 2) (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hσ : 0 < v.massRate) (hρ : 8*(2*v.massRate) < r.c)
    (hβ : 8*(2*v.massRate) < d.s.β/120) :
    ∀ᶠ l in atTop,
      (∀ᶠ n in atTop, ∀ p : Walk W m B (x n) b l,
        p.Control J A (|u|+1) r → (p.plan A).Safe (c n)) ∧
      ∀ Z : ℕ → ℕ → Record.Box,
        RouteSync v φ W d m B b l J A (|u|+1) r x c Z →
        ∃ D : ℝ, RouteDirect φ W m B b l J A (|u|+1) r x c Z ∧
        RouteApprox φ W x c Z α r D ∧
        (∀ᶠ j in atTop, ∀ᶠ n in atTop,
          v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) (Z n (j+1))) j ∧
          v.LowError φ W d B s m (Z n) j ∧ v.WindowFacts φ W d B s m (Z n) j) := by
  obtain ⟨w,ε,hw₁,hw₂,hε,htest⟩ := VaryEndpoint.meter_probe hν hpos
  have hb := hfixed.positive
  obtain ⟨K,hK,_,hm',hk⟩ := extended_budget s.beta hu
  have hk' : 8*(10*s.setup.δ)*K < 1/100 := by
    have hu' : s.setup.δ ≤ d.s.β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hu'])
      (zero_le_one.trans hK)) hk
  obtain ⟨_,hta,hm₁⟩ := hquart (Outer.threshold φ + 1)
  obtain ⟨_,_,ht'⟩ := hta.survey (by norm_num) hb g.half.half hh hK hk' (hm₁ K hm')
  have hd' : d.s.β/2/2 ≤ 10*s.half.half.δ := by
    change d.s.β/2/2 ≤ 10*s.δ
    linarith only [s.beta,hd]
  have hactive := meter_active hb hd' hready.half.half hexit ht' hT hw₁ hw₂ (half_pos hε)
  have hread := read_on m r B J (|u|+1) b.pos.1 (by linarith only [hu]) hA
    hscan.2.1 g.profiles hactive
  filter_upwards [meter_survival hw hw₁ hw₂ hε hα hα' hJ hscan.1 hl hread] with l hsurv
  constructor
  · filter_upwards [hsurv,htest] with n hn ht p hp
    exact hn p hp _ ht
  intro Z hZ
  obtain ⟨D,_,hD⟩ := hZ.approx hw hα hα' hl
  have h₀ : |u|+1 ≤ 4+2*|u| := by linarith only [abs_nonneg u]
  have hres := hZ.joint hD hw hα hw₁ hε htest hactive hscan.2.2 hM hL hb hd
    (hfixed.available s m hready) hσ hρ hβ hfixed.seeds data h₀ hg
  refine ⟨D,hZ.direct hw,hD,?_⟩
  filter_upwards [hres] with j hj
  filter_upwards [hj] with n hn
  exact ⟨hn.2.1,hn.2.2,hn.1⟩

end Critical.Shield.Method.Vary.MatrixStart
