import PaperAlignment.CommonSafeRange
import PaperAlignment.SecantFlightSource
import PaperAlignment.SecantFlightPoint

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantFlightCloseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth

variable {C₀ Z₀ θ₁ : ℝ} {d : GridDrop.Rates β C₀ Z₀ θ₁}

variable {f₀ : ℝ}
variable [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ C₁ α₁ β₀ : ℝ}

attribute [local instance] Room.SpanBundle.meas

variable {H C₂ D₂ E : ℝ}

variable {K₀ A₀ P₀ V₀ : ℝ}

variable {g : Gauge W φ m B M}

variable {Q : (ℕ → Ω) → UnitTorusOperator}

local notation "n₀" => g.grid.firstFace y
local notation "D₁" => g.gridPhase n₀ (b r)
local notation "α₀" => kinetic (b r)

variable {ε : ℝ}
theorem flight_closing (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hξ : 0 < ξ) (hd₀ : 0 ≤ δ) :
    ∀ᶠ N : ℝ in atTop, ∀ {M y r l Z J R C D₀ K C₂ : ℝ} {g : Gauge W φ m B M}
      {a m₀ L : Coordinates.Kinetic} {b : ℝ → State} {Q : (ℕ → Ω) → UnitTorusOperator}
      {u₀ : Fast},
    g.SafeOrbitSite b r l y N (Z/N) J R C L →
    ∀ o : SafeOrbitRange g y N J R δ ξ C,
    g.Shot y → r ∈ Ioo (0:ℝ) 1 →
    |u₀.1| ≤ N*(Z/N) → u₀.2 = (N*(Z/N)) • L →
    Meter.scalarClock N (kinetic (b r)) L ((b r).2.1^2) (2*(b r).2.1*l/(Z/N)) * (N*(Z/N)) =
        u₀.1 →
    (∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (b t)‖ ≤ β/1024) →
    ‖a‖ ≤ β/2048 → ‖m₀‖ ≤ β/1024 →
    HasDerivAt (fun t => kinetic (b t)) ((Z/N) • L) r →
    (∀ᵐ z ∂law₀, HasDerivAt (fun u =>
      Meter.reaction (g.gridPhase (g.grid.firstFace y) (b u)) (τ (-y)) a z) (Q z) r) →
    Meter.KernelReader W Q → Meter.Mark Q →
    -M+Real.log 32/2 ≤ y → 2*Real.pi*Real.sqrt (τ (-y)) ≤ 1 →
    ‖kinetic (b r)-m₀‖ ≤ 2*N^(-ε) →
    Meter.SegmentFlightMargin β D₀ o.H N δ ξ ε → Meter.Control D₀ C₂ →
    Meter.capacity o.H ≤ K/2 → C₂*(1+Meter.capacity o.H) ≤ K/2 →
    let d := g.gridPhase (g.grid.firstFace y) (b r)
    let x := kinetic (b r)
    Meter.SegmentSafe d (τ (-y)) x m₀ (τ (-y)/(β/2)) →
    Meter.SegmentCumulants law₀ D₀ N (N*(Z/N)) ξ (τ (-y)) x m₀ d
      (Meter.moved d (τ (-y)) a Q x) ∧
    AtAnchor (N • Meter.tangent (Meter.reading law₀ N (τ (-y)) d x)
      (Meter.measuredShift law₀ N (τ (-y)) a d Q x)) u₀ (N*(Z/N)) (K/2) N (N^(-δ)) := by
  filter_upwards [Room.segment_terminal W φ m B hξ,eventually_ge_atTop (1/(β/2))]
    with N hterm hcost
  intro M y r l Z J R C D₀ K C₂ g a m₀ L b Q u₀ e o p₀ hr h₁ h₂ hclock hs ha hm hder hp hq hmark
    hstart hπ hm₀ hmar hct hK hK' d x hsafe
  have hy : -M ≤ y := by linarith only [e.start,g.pos]
  have hy' : y < -β*M := by linarith only [e.stop,mul_pos q.beta g.pos]
  have ht : τ (-y) ≤ 1 := by
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr
      (hy'.le.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) g.pos.le)))
  obtain ⟨_,_,_,_,⟨hw⟩⟩ := o.replay
  obtain ⟨d₁,hbal,_,_,hj₀⟩ :=
    e.flight_source o.rotation o.supply p₀ hr h₁ h₂ hclock hs ha hder hp hq hmark
  have hh := hs _ (Ioo_subset_Icc_self hr)
  have hg := p₀.gap_prefix g e.safe.toInside hh hh
  have ha' := p₀.gap_prefix g e.safe.toInside hh (ha.trans (by linarith only [q.beta]) : ‖a‖ ≤ β/1024)
  have hY := hq.move (d₁.home.kernelReader p₀.bound hg.origin) hg.origin a
  have hmark' := ha'.origin.transport_reference hg.origin hmark
  obtain ⟨_,_,hmn,hbd,_⟩ := hterm (L₀:=L) d₁ p₀ (hh.trans (by linarith only [q.short]))
    hg.origin hsafe (hh.trans (by linarith only [q.short])) (hm.trans (by linarith only [q.short]))
    ht hπ e.lower e.positive o.mean hY o.reference o.compare o.large o.motion hy hy'
    (fun hx => o.span g e.lower e.upper e.safe hh e.interior p₀ hstart hy' hx d₁.ht)
    (by rw [sub_self,norm_zero]; positivity) hmark'
  have hfin := Room.scalar_budget hbal hw hy hy'.le ht e.free e.regular hr o.rotation.large
    e.lower o.rotation.cost hs ha e.positive e.unit hder e.slope e.mass hp hq o.rotation.rate
    o.rotation.nonneg hcost hmn hj₀
  have hN := o.rotation.large
  have hn₀ := zero_lt_one.trans_le hN
  have hsmall : ‖kinetic (b r)‖ ≤ 2*N^(-(1/2:ℝ)) := by
    refine e.safe.small.trans ?_
    rw [Real.rpow_neg hn₀.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
    exact div_le_div₀ (by norm_num) (by norm_num) (Real.sqrt_pos.mpr hn₀) (Real.sqrt_le_sqrt e.lower)
  refine hmar.point hj₀ hN (mul_pos hn₀ e.positive) hd₀ hsmall hm₀ hsafe hmark' hfin ?_ hct hK hK'
  rw [mul_div_cancel_left₀ _ hn₀.ne']
  exact hbd

end Gauge
end Critical.Shield.Method.Vary
