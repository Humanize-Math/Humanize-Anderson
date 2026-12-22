import PaperAlignment.SecantDepth
import PaperAlignment.SecantOrbitSite

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantControlFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Q σ : ℝ} {a : Coordinates.Kinetic} {f : ℝ → State}

/-- The L¹²⁸ norms of the physical responses include the actual corrections
at all previous blocks. The expression does not depend on the comparison
size used by the discrete recurrence. -/
def NaturalResponse (v : Gauge W φ m B L) (x e : State) (S : ℝ) : Prop :=
  ∃ (h : v.Room (-L,x,0)) (Γ I : Type) (_ : MeasurableSpace Γ)
    (d : FlatTape h Γ I) (z : Bounds),
    d.Begins z ∧ ∀ i ≤ d.plan.J,
      let X := fixedColumn d.start x.2.1 e
      d.depth i X ≠ ⊤ ∧ d.start^2 * |e.1| + (d.depth i X).toReal ≤ S

theorem SecantWalk.response
    (hw : v.SecantWalk (f r) (arcDirection f r l (σ • a)) C (Q*σ))
    (hn : 1 ≤ N) (hs : 0 < σ) (hQ : 1 ≤ Q)
    (hg : |σ⁻¹*l| ≤ 800/Real.sqrt N) (ha : ‖a‖ ≤ 1) :
    v.NaturalResponse (f r) (arcDirection f r l (σ • a)) ((2*C+1)*(1601*(Q*σ))) := by
  obtain ⟨h,Γ,I,mi,d,z,hd,hb,hc⟩ := hw
  have hp := secant_velocity_price (f := f) (r := r) hn hs hQ hg ha
  have hh := hd.secant_depth hp
  refine ⟨h,Γ,I,mi,d,z,hb,fun i hi => ⟨(hh.2 i hi).1,?_⟩⟩
  exact (hh.2 i hi).2.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hc]) (by positivity))

theorem SecantOpening.control (o : v.SecantOpening T N J)
    (h : v.ZeroMassTrack J R T p z c) (w : v.ChordStrip J R A T)
    (hx : Trajectory.Body.Safe β J L p) (hz : Trajectory.Body.Safe β J L z)
    (hi : i < k) (hn : 1 ≤ N) (hl : N ≤ L) (hu : L ≤ 2*N)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, ‖arcMatrix p z k i t - chordAnchor p z k i‖ ≤ (L^4)⁻¹)
    (hQ : 1 ≤ Q) (hc : 0 ≤ C) (hJ : 4*(2*C+1)*1601*Q < J) :
    ∀ᵐ r : ℝ, r ∈ Ioo (0:ℝ) 1 → 0 < arcSize N p z k →
      let f := secantPath p z c k i
      let e := secantJet p z c k i r N
      let σ := arcSize N p z k / N
      v.SecantWalk (f r) e C (Q*σ) →
      HasDerivAt f e r ∧
      v.NaturalResponse (f r) e (2*(2*C+1)*1601*Q*secantNorm L p z k) ∧
      cellMassSpeed L N J σ f r ∧
      v.TerminalControl (f r) e (1601*Q*σ) ∧
      ∀ {d H η : ℝ}, 65 ≤ d → 1280001 ≤ H → η ≤ 1 → arcFee N ≤ η →
        let a := chordAnchor p z k i
        let F := Meter.chordBare N p z k i
        let U := secantDirection N p z k
        let Z := arcSize N p z k
        let g := v.stripTable y p z c k i r
        Meter.Close (F r) (deriv F r) a U ((g.data μ₀ a U Z N).b 0)
          ((g.data μ₀ a U Z N).v 0) Z N d η H := by
  filter_upwards [h.secant_line w hx hz hi,o.start (y:=y) h w hx hz hi hn hl hu hm] with
    r hf hg hr hw f e σ hd
  have hp := zero_lt_one.trans_le hn
  have hs := div_pos hw hp
  have ht := secant_slope (Chord.safe_ends hx hz v.pos) w.region.range w.region.small
    o.rates.small hi hr hp hl hw
  have ha := secantDirection_bound hp p z k
  obtain ⟨hv,he⟩ := SecantWalk.velocity (f := f) (r := r)
    hd hn hl hs hQ ht ha hJ
  have hb := SecantWalk.response (f := f) (r := r) hd hn hs hQ ht ha
  refine ⟨(hf hr).arc_direction (arcMatrix_derivative hp hw i r),?_,hv,he,hg hr hw hv⟩
  obtain ⟨h₀,Γ,I,mi,d,z₀,hb₀,hb⟩ := hb
  refine ⟨h₀,Γ,I,mi,d,z₀,hb₀,fun i hi => ⟨(hb i hi).1,?_⟩⟩
  refine (hb i hi).2.trans ?_
  have h₀' := (secantNorm_compare hp hl hu p z k).2
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₀' (by positivity : 0 ≤ Q)) (by norm_num : (0:ℝ) ≤ 1601))
    (by positivity : 0 ≤ 2*C+1)).trans_eq (by ring)


end Gauge
end Critical.Shield.Method.Vary
