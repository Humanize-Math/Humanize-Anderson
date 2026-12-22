import Critical.ClockProfileTrim

/-! A first trace test pays all kinetic jumps and both terminal determinant corrections. -/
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


theorem PeelControl.full_trim (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N → N ≤ b.p.N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {i C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G i C D N K δ),
        i ≤ 1 → 256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → p.ω ≤ 1 →
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        matrixCube G (1/Real.sqrt N) → δ ≤ 1/2 →
        |(shift r (p.index 0) (p.time 0)).trace| ≤ 512/N → p.Contracts →
        p.Full ∧ p.Bill ∧ p.Small := by
  filter_upwards [h.directional_length (scope:=scope) d,h.profile_uniform (scope:=scope) hb d,
    h.jump_pay (scope:=scope) d,eventually_gt_atTop (0:ℝ)] with N hp hr hjump hN
  obtain ⟨c,hc,hn,ht,hd⟩ := hp
  intro b hl hu hM hv i C D K δ G r p hi hC hk hw ha hs hG hG' hδ hshift hf
  have he := hv.1.origin
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hc' : 8 ≤ C := by linarith only [hC]
  have hmount : p.Mounted c := fun j =>
    shift_size (even_mode he (p.prior j) (p.low j)) (hd b hl hv r _ (p.prior j) _ (p.low j))
  have hsqrt : Real.sqrt N = c^8 := by
    rw [hn,show c^16 = (c^8)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hsqrt] at hG'
  refine ⟨?_,p.paid hc hn hδ hc' (hjump b hl hv r p.cube (by linarith only [hg])) hmount,
    p.small_start hc hn hC hG' hmount hshift⟩
  intro j hj t h₁
  have hx := p.subarc h₁
  have h₂ := p.prior j
  have hh := hd b hl hv r _ h₂ t hx
  obtain ⟨hy,hy'⟩ := hr b hl hv r _ h₂ t hx
  obtain ⟨hz,hz',hz''⟩ := running_bounds hN hl hu hc' hk
    (show 1/2 ≤ Real.sqrt G.det by linarith only [hg]) (by linarith only [hg]) hy hy'
  obtain ⟨ht₀,ht₁⟩ := p.limits hj h₁
  exact connected_fit hc hn p.ctrl hi p.unit p.reserve p.rate hw ht₀ ht₁ ha p.jacobian
    p.cube hs (bounded_time ht hM h₂ hx) (even_mode he h₂ hx) hh
    (trace_size p.jacobian p.cube hh he h₂ hx) hz hz' hz'' (hf j hj t h₁)

end Critical.Shield.Method
