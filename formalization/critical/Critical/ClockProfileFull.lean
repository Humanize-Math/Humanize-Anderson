import Critical.ClockProfileFrame

/-! Physical three-contraction criterion on an arbitrary observed prefix. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}


open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}


variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}



variable {N c : ℝ}


theorem PeelControl.full_frame (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N → N ≤ b.p.N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {i C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Frame r G i C D N K δ),
        i ≤ 1 → 8 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → p.ω ≤ 1 →
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        p.Contracts → p.Full := by
  filter_upwards [h.directional_length (scope:=scope) d,h.profile_uniform (scope:=scope) hb d,
    eventually_gt_atTop (0:ℝ)] with N hp hr hN
  obtain ⟨c,hc,hn,ht,hd⟩ := hp
  intro b hl hu hM hv i C D K δ G r p hi hC hk hw ha hs hG hf j hj t h₁
  have hx := p.subarc h₁
  have h₂ := p.prior j
  have hh := hd b hl hv r _ h₂ t hx
  have he := hv.1.origin
  obtain ⟨hy,hy'⟩ := hr b hl hv r _ h₂ t hx
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  obtain ⟨hz,hz',hz''⟩ := running_bounds hN hl hu hC hk
    (show 1/2 ≤ Real.sqrt G.det by linarith only [hg]) (by linarith only [hg]) hy hy'
  obtain ⟨ht₀,ht₁⟩ := p.limits hj h₁
  exact connected_fit hc hn p.ctrl hi p.unit p.reserve p.rate hw ht₀ ht₁ ha p.jacobian
    p.cube hs (bounded_time ht hM h₂ hx) (even_mode he h₂ hx) hh
    (trace_size p.jacobian p.cube hh he h₂ hx) hz hz' hz'' (hf j hj t h₁)

end Critical.Shield.Method
