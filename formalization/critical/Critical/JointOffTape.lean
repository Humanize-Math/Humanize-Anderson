import Critical.JointOffCut

/-! The earlier event and the completed tape are independent even
if the earlier data go beyond the retained index. Use the larger of
the two tape depths and its exact padding. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

variable {β D E t u : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {k l : ℕ} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}

theorem extend {A : Set (Space Ω)} {Y : Set UnitTorus}
    (h : m.localized W φ p.i p.r k Y A) (hl : k ≤ l) : m.localized W φ p.i p.r l Y A := by
  obtain ⟨S,hs,he,hS⟩ := h
  let view (a : Tape l) : Tape k := fun z => a (Fin.castLE (Nat.add_le_add_right hl 2) z)
  have hm : Measurable view := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  refine ⟨view ⁻¹' S,hs.preimage hm,he,?_⟩
  exact fun a b ha => hS _ _ fun _ => ha _

theorem independent {A : Set (Space Ω)} {y : UnitTorus} {R : ℝ}
    (hk : k < p.r.k) (hl : l < p.r.k) (hu : 0 < u)
    (hR : 0 < R) (hd : R + m.padding φ p.i p.r l ≤ u)
    (hp : m.padding φ p.i p.r k ≤ u/2) (hr : R ≤ u/2)
    (ha : m.localized W φ p.i p.r l (testing R y) A)
    (Y : Tape k → ℝ) (hy : Measurable Y) (ε : ℝ) :
    IndepSet A {ω | ε < |Y (wipe u y (m.data W φ p.i p.r k ω))|} (supply P) := by
  let d := max k l
  let a := m.padding φ p.i p.r d
  have hc : R+a ≤ u := by
    rcases max_choice k l with h|h
    · change R + m.padding φ p.i p.r (max k l) ≤ u
      rw [h]
      linarith only [hp,hr]
    · simpa only [a,d,h] using hd
  let C := (Metric.ball y (3*u))ᶜ
  let U := Metric.closedBall y u
  have hb : m.localized W φ p.i p.r k C {ω | ε < |Y (wipe u y (m.data W φ p.i p.r k ω))|} := by
    refine ⟨{b | ε < |Y (wipe u y b)|},
      measurableSet_lt measurable_const (hy.comp (wipe_measurable u y k)).abs,rfl,?_⟩
    intro b b' he hh
    have hh' : wipe u y b = wipe u y b' :=
      funext fun l => ContinuousMap.ext fun x => wipe_local hu he l x
    change ε < |Y (wipe u y b')|
    rw [← hh']
    exact hh
  refine m.localized_indep W φ p.i p.r (max_lt hk hl) Metric.isClosed_closedBall.isCompact
    (show IsCompact C from Metric.isOpen_ball.isClosed_compl.isCompact) (U := U) (V := Uᶜ)
    ?_ ?_ disjoint_compl_right (extend (p := p) ha (le_max_right k l))
      (extend (p := p) hb (le_max_left k l))
  · intro x hx z hz
    apply Metric.mem_closedBall.mpr
    refine (dist_triangle z x y).trans ?_
    exact ((add_le_add (Metric.mem_closedBall.mp hz) (Metric.mem_closedBall.mp hx)).trans_eq
      (add_comm _ _)).trans hc
  · intro x hx z hz hz'
    apply hx
    apply Metric.mem_ball.mpr
    have h₀ : dist x z ≤ a := (dist_comm _ _).trans_le (Metric.mem_closedBall.mp hz)
    have h₁ : dist z y ≤ u := Metric.mem_closedBall.mp hz'
    exact (dist_triangle x z y).trans_lt (by linarith only [h₀,h₁,hc,hR,hu])

namespace Replay
variable (h : Replay W φ m p k ht V D E)

def proxy (ψ : Test) (u : ℝ) (y z : UnitTorus) (b : Tape k) : ℝ :=
  let g := removed (2*u) (y-z) ψ
  let c := move (-z) b
  h.read ψ c - h.read g c - ((∫ w, h.raw ψ z w ∂(supply P)) - ∫ w, h.raw g z w ∂(supply P))

theorem proxy_measurable (ψ : Test) (u : ℝ) (y z : UnitTorus) :
    Measurable (h.proxy ψ u y z) :=
  (((h.measurable_read ψ).comp (move_measurable (-z) _)).sub
    ((h.measurable_read _).comp (move_measurable (-z) _))).sub measurable_const

theorem proxy_bound (hu : 0 < u) (hd : D ≤ u) (y z : UnitTorus) (ψ : Test) (ω : Space Ω) :
    |(h.price ψ z ω - h.proxy ψ u y z (wipe u y (m.data W φ p.i p.r k ω))) -
      h.price (removed (2*u) (y-z) ψ) z ω| ≤ ‖ψ‖*E := by
  refine le_trans (le_of_eq ?_) (h.compare hu hd y z ψ (m.data W φ p.i p.r k ω))
  congr 1
  unfold price centeredKernelStatistic proxy raw
  dsimp only
  ring

end Replay
end Critical.Shield.Alarm.OffBall
