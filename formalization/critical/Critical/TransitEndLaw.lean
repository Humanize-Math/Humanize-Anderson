import Critical.TransitEndAnchor
import Critical.TransitEndSensor
import Critical.TransitFreezeRays

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndLawInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


/-- Test the law once, at the end of the actual block schedule of this slot.
The law at a common endpoint is always the underlying physical law; the
two adjacent slots are allowed to use different dampings. -/
theorem end_law_rays (hb : β ≤ 1/100000000)
    (hs : ∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Supplied)
    (hw : ∀ᶠ M in atTop, ∀ s : Gauge W φ m B M, s.Works J R)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hk : Seed.View.D q ≤ K) (hc : C ≤ K) (ha : 10*α ≤ Critical.Budget.tau Critical.Budget.a)
    (he : ∀ᶠ N in atTop, IntegerSites W φ m B J R N) (r : Rules) :
    ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      LawRays W φ m B J R N Z K α (observe W φ m B J R
        (observe W φ m.half B J R (observeEnd W φ m B J R C α r))) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hs.and (hw.and (hg.and he)))
  obtain ⟨T',hT'⟩ := eventually_atTop.mp ((Seed.View.charges q hb).and
    ((Gauge.large_tests W φ m B hb).and (Gauge.rooms W φ m B J R)))
  obtain ⟨ε,hε⟩ := Freeze.tolerance (show 0 < 10*q.δ from by have := q.pos; positivity)
  have he := hε.positive
  filter_upwards [eventually_ge_atTop ((1/ε)^2),eventually_ge_atTop T,
    eventually_ge_atTop T',eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (256*q.setup.loss.K*q.setup.M)] with Z he₀ h₀ h₁ hZ ht N hN
  intro L hl hu n hn hn'
  let A := max N (n:ℝ)
  have ha₀ : N ≤ A := le_max_left _ _
  have ha₁ := hN.1.trans ha₀
  obtain ⟨g⟩ := (hT A (h₀.trans ha₁)).2.2.1
  refine ⟨g.still A,?_⟩
  intro w h
  have ha₂ : A ≤ -w.1 := max_le h.bottom (by linarith only [h.range.1.2])
  have ha₃ : A ≤ 4*Z := by linarith only [ha₂,h.top,hu,hN.2]
  have hi : ⌊A⌋₊ = n := (Nat.floor_eq_iff g.pos.le).mpr
    ⟨le_max_right _ _,max_lt hn' (by linarith)⟩
  obtain ⟨v,i,hv⟩ := h.gauge
  have hM := hT _ ((h₀.trans hN.1).trans h.bottom)
  have hm := v.obtain_view (hM.1 v) ((hT' A (h₁.trans ha₁)).1 _
    ⟨ha₂,by linarith only [h.top,hu,ha₀,hN.1,hZ]⟩)
    (hM.2.1 v) hv (by linarith only [h.bottom,hu])
  have hr : matrixCube (record v.pos w.2.1).G ε := by
    rw [(values v.pos _ hv.valid.toInside).2.2]
    have hs' := Real.le_sqrt_of_sq_le ((he₀.trans hN.1).trans h.bottom)
    apply Trajectory.Body.cube _ (hv.valid.small.trans ?_)
    exact (div_le_iff₀ ((by positivity : 0 < 1 / ε).trans_le hs')).mpr
      (by simpa only [mul_comm] using ((div_le_iff₀ he).mp hs'))
  refine ⟨h.range,?_,?_⟩
  · have hj : -w.1 ≤ (n:ℝ)+1 := by linarith only [h.range.1.1]
    have hcost := (ht.trans hN.1).trans h.bottom
    simp only [stateLaw,Gauge.still,dif_pos v.pos]
    rcases hj.eq_or_lt with hj|hj
    · obtain ⟨u,hb⟩ := (hT N (h₀.trans hN.1)).2.2.2 L hl hu n hn hn' g w h hj v
      have hh := g.on_edge v w.2.1 u hm ha₂ (by rw [hi,hj]) hcost hb
      exact g.terminal_edge v w.2.1 ha₁ ha₃ hZ.le u hh ha₂ (by rw [hi,hj]) hcost hε hr hk ha
    have hflo : ⌊-w.1⌋₊ = ⌊A⌋₊ := by
      rw [hi]
      exact (Nat.floor_eq_iff v.pos.le).mpr ⟨(le_max_right _ _).trans ha₂,hj⟩
    exact g.terminal_measure v w.2.1 ha₁ ha₃ hZ.le hm ha₂ hflo hε hr hk ha
  intro f hf
  have hlarge := (hT' A (h₁.trans ha₁)).2.1 A ⟨le_rfl,by linarith only [g.pos]⟩ g
  obtain ⟨hj,hy⟩ := g.test_index hlarge.charges
  let p : g.Shot (-Critical.Budget.a*A) := ⟨hj,hy⟩
  have hroom := (hT' N (h₁.trans hN.1)).2.2 g hi ha₀ w ha₂ h
  have hf' := end_controlled hf ha₁
  refine ⟨p.near_still hlarge hf' hroom,?_⟩
  intro d hd t ht
  apply (end_good.mp (views_good.mp (views_good.mp hd).1).1).2 hl hn' h g f hf' t
  refine lt_of_le_of_lt (mul_le_mul hc (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    ((zero_le_one.trans (Seed.View.one q)).trans hk)) ht
  linarith only [mul_le_mul (le_max_left α 0) ha₁ hZ.le (le_max_right _ _)]

end Critical.Shield.Method.Vary
