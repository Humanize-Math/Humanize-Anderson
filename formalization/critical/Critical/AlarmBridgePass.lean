import Critical.AlarmBridgeRows

/-! Local exclusions on the physical pre-insertion fields suffice
for control of the variation in mass of all earlier decisions. -/
noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgePassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 238000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {R A t c v : ℝ} {a : Course (Space Ω) m}
    {rates : Contact.Rates} {f : ℕ}

def fault (a : Course (Space Ω) m) (f j : ℕ) (u : Fin (a.r.tiles j).n) : Set (Space Ω) :=
  let t := a.r.t (j+1)
  let w := Real.sqrt t
  let Q := a.pre j
  let c₀ := sensorRef q.setup a.a
  let n : ℝ := ⌊a.i.length⌋₊
  {z | ∃ y, dist y ((a.r.tiles j).center u) ≤ w ∧
    ((Screen.rayleigh c₀ (Screen.form (Q.A z)) t (testing (m.width.B*w) y) < 6*(10*q.setup.δ) ∧
       (m.probes w).run Q c₀ t (m.C*n*w) z y < 2*m.H) ∨
      ∃ l, a.i.length^f*(t/(10*q.setup.δ))^2 <
        fourth (resolved (Local.op c₀ (Q.A z) t) ((m.probes w).p l y)))}

def passes (a : Course (Space Ω) m) (P : ProbabilityMeasure Ω) (f : ℕ) :=
  ∀ j < a.r.k, ∀ u, (supply P).real (fault a f j u) ≤
    Real.exp (-(|m.badRate|+12)*a.i.length)

def Fallback (J R : ℝ) (f : ℕ) :=
  ∀ x : State, Trajectory.Body.Safe β J N x →
    Interior (s.sample x) P R (terminalValue (s.sample x) P) → passes (s.sample x) P f

theorem margin (hx : Trajectory.Body.Safe β J N x) : |(s.massRay hx).margin| ≤ 2*β/1000 := by
  change |(record s.pos x).i.y*Real.sqrt (record s.pos x).G.det/(record s.pos x).i.length-1| ≤ _
  rw [clock_eq s.pos x hx.toInside,(values s.pos _ hx.toInside).2.2,record_length]
  exact hx.clock

private theorem tested (ha : 5*R ≤ rates.height φ β J) (hx : Trajectory.Body.Safe β J N x)
    (hi : Interior (s.sample x) P R u) :
    ActiveDomain W φ q m 2 B J rates (s.sample x) := by
  exact ⟨s.valid hx,fun i h t ht => (hi.bound _ h.le t ht).trans_le
    (mul_le_mul_of_nonneg_right ha (s.sample x).i.variance_pos.le)⟩

def Tested (J R : ℝ) (rates : Contact.Rates) (f : ℕ) :=
  ∀ {x : State} (hx : Trajectory.Body.Safe β J N x) {c : ℝ},
    Trajectory.Body.Safe β J N (c,x.2) →
    Interior (s.sample (c,x.2)) P R (terminalValue (s.sample (c,x.2)) P) →
    let b := s.massRay hx
    b.verified c ∧ ActiveDomain W φ q m 2 B J rates (b.courseAt c) ∧ b.clear c f

theorem testing_all (h : Reset.Control W φ m B J (rates.height φ β J))
    (ha : 5*R ≤ rates.height φ β J) (f : ℕ) :
    ∀ᶠ N in atTop, ∀ s : Gauge W φ m B N, s.Fallback J R f → s.Tested J R rates f := by
  filter_upwards [final_fourth h ha] with N he
  intro s hf x hx c hc hi b
  have hh := he s hx hc hi
  have ht := s.tested ha hc hi
  have hu := hf _ hc hi
  have hw := hi.trusted
  rw [s.on_ray hx hc.mass] at ht hu hw
  exact ⟨⟨hc.mass,hw,hh⟩,ht,hu⟩

theorem crossing (norms : Collar.normalized m) (hb : 0 < B)
    (hd : SurveyBounds W φ m (2+1) B (ActiveDomain W φ q m 2 B J rates) (|m.badRate|+12))
    (hc : Reset.Control W φ m B J (rates.height φ β J))
    (ha : 5*R ≤ rates.height φ β J) (f : ℕ) :
    ∀ᶠ N in atTop, ∀ (s : Gauge W φ m B N), s.Fallback J R f →
      ∀ {x : State} (hx : Trajectory.Body.Safe β J N x) {c : ℝ},
      (∀ᶠ v in 𝓝 c, Trajectory.Body.Safe β J N (v,x.2) ∧
        Interior (s.sample (v,x.2)) P R (terminalValue (s.sample (v,x.2)) P)) →
      s.feedback norms x hx c := by
  obtain ⟨p,hp,hr⟩ := MassRay.rows_of_faults norms hd hb f
  filter_upwards [testing_all hc ha f,hr,MassRay.prepared W φ m B hp] with N he hj hw
  intro s hf x hx c hh
  have ht := he s hf (x := x)
  obtain ⟨h₁,h₂,h₃⟩ := ht hx hh.self_of_nhds.1 hh.self_of_nhds.2
  apply hw (s.massRay hx) (s.margin hx) h₁ _ norms
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with v hv
  obtain ⟨h₄,h₅,h₆⟩ := ht hx hv.1 hv.2
  exact ⟨h₄,hj (s.massRay hx) h₁ h₄ h₂ h₅ h₃ h₆⟩

end Gauge
end Critical.Shield.Method.Vary
