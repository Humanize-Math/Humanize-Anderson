import Critical.SpatialRestartOrbitPath
import Critical.TangentDuoVariance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitMarkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000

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


open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Room

variable (h : g.Room (-M,x,0)) (hw : ∀ᶠ u in 𝓝 (-M,x,(0:State)), g.Room u)


open Cubic.Feed (Low Covariances tangentSize pairSize)
open LinearFlow.Meter (metricSymbol)

local notation "endTime" => -β*M


variable [StandardBorelSpace Ω] [Nonempty Ω]
attribute [local instance] dual
variable {f d₀ : ℝ} {e : State}



open Cubic.Feed (packet limitAt contrastPath relativeJumps Wide)
local notation "dir" => TwoLoop.Return.Difference.direction


open Cubic.Feed (cubicGap)

variable {h}


variable {H K₀ A₀ : ℝ}

include hw in
theorem PathProbes.rotating_mark_inside
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ)
    (hy : y ≤ -(2*β)*M) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel x) (hf : 0 < f)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (q₁ : g.Shot (endTime))
    (he : EvidenceLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hstart : Real.log (Tangent.Radii.radius N M θ 0) ≤ y)
    (hkin : ‖kinetic x‖ ≤ Meter.radius) (hL : ‖L‖ ≤ 1) (hK : Meter.LeadingBounds K)
    (_hk₁ : 2*K^5 ≤ Tangent.Origin.root N^2) (hk₂ : K ≤ Tangent.Origin.root N^75)
    (hsz : Cubic.Feed.Scalar.RotatingSize N K K₀ A₀)
    (hB : h.RotatingBand e L (Tangent.Radii.radius N M θ 0) (-(2*β)*M) N σ K K₀ A₀)
    (hi₀ : let t := Tangent.Radii.radius N M θ 0
      |(g.scheduled p hb (Nat.zero_le _)).varianceRow h hw t (readingVelocity t x.2.1 e)/σ| ≤ 2000000/N) :
    let t := Tangent.Radii.radius N M θ 0
    |q₀.varianceRow h hw t (readingVelocity t x.2.1 e)/σ| ≤ Cubic.Feed.Scalar.markPrice K/N := by
  intro t
  let c₀ := Meter.leading (kinetic x)
  let d₁ := Meter.leadingMark (kinetic x) L
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  let r := Real.log t
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let V := h.records t X
  let v₁ n z := Cubic.Feed.Scalar.mark law₀ (V n z) σ
  have ht₀ := g.strip_shot (show -M ≤ -(2*β)*M from
    hr.trans (hstart.trans hy)) (show -(2*β)*M ≤ endTime from
      mul_le_mul_of_nonneg_right (by linarith only [q.beta]) g.pos.le)
  have ht₁ := g.grid.first_le (hy.trans ht₀.arc.2)
  have h₀ : |v₁ i r| ≤ 2000000/N := by
    change |Cubic.Feed.Scalar.mark law₀ (h.records t X (g.grid.firstFace r) r) σ| ≤ _
    rw [((g.scheduled p hb (Nat.zero_le _)).scalar_start h hw t σ X).2]
    exact hi₀
  have hb₀ : h.RotatingBand e L t y N σ K K₀ A₀ := by
    intro n hₙ z hz hu
    exact hB n ⟨hₙ.1,hₙ.2.trans ht₁⟩ z hz ⟨hu.1,hu.2.trans hy⟩
  have hp := (g.scheduled p hb (Nat.zero_le _)).arc
  have hij := g.grid.first_le (hstart.trans q₀.arc.2)
  have hn' := zero_lt_one.trans_le hn₀.1
  have hstart' := hK.range hkin hL hn'
    (hb₀ i ⟨le_rfl,hij⟩ r hp ⟨le_rfl,hstart⟩).1
  obtain ⟨hlo,hup,_⟩ := hb₀ j ⟨hij,le_rfl⟩ y q₀.arc ⟨hstart,le_rfl⟩
  have hfinish := hK.range hkin hL hn' hlo
  have h₁ : |h.scalarValue e t N σ c₀ d₁ r| ≤ Cubic.Feed.Scalar.startPrice K :=
    Cubic.Feed.Scalar.start_price hn' hstart' h₀
  have hs₁ := Cubic.Feed.Scalar.start_large hK.1
  have h₃ := d.rotating_scalar hw p hn hb hi hx hs hy q₀ hn₀ ha hl fr hf hg' hsp he₁ q₁
    he hm hstart (by norm_num : (0:ℝ) < 1/200) hkin hL hK hk₂ hsz hb₀ hs₁
    (by linarith only [h₁,hs₁])
  norm_num at h₃
  rw [← (q₀.scalar_start h hw t σ X).2]
  refine Cubic.Feed.Scalar.mark_price hn' hfinish (hK.2 _ hkin).1 hup ?_
  change |h.scalarValue e t N σ c₀ d₁ y| ≤ _
  linarith only [h₁,h₃,abs_sub_abs_le_abs_sub (h.scalarValue e t N σ c₀ d₁ y)
    (h.scalarValue e t N σ c₀ d₁ r),hs₁]


/-- The measured covariance of the unnormalised path follows from the
scalar error bounds on the full comparison interval. -/
theorem PathProbes.rotating_marked_until {h : g.Room (-M,b r,0)}
    (d : h.PathProbes (arcDirection b r l (σ • L)) (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample (b r)) P R u) (hx : Trajectory.Body.Safe β J M (b r))
    (hs : 0 < σ) (hL : ‖L‖ ≤ 1) (hmass : cellMassSpeed M N J σ b r)
    (hsl : |σ⁻¹*l| ≤ 800/Real.sqrt N) (hj : J ≤ M) (hM : 800 ≤ M)
    (hn₀ : Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel (b r)) (hf : 0 < f)
    (he₁ : Cubic.Feed.Early β M) (he₀ : Cubic.Feed.Early (β/4) M)
    (he : EvidenceLift W φ m B J R f d₀ N) (hm : MovingProbes m)
    (hR : 0 ≤ R) (hN₀ : 320*R ≤ Tangent.Origin.root N)
    (hc : g.TerminalControl (b r) (arcDirection b r l (σ • L)) (Real.exp (β/2*M)*σ))
    (hlaw : BackLaw W φ m B f d₀ M)
    (hbase : ScalarAtBase W φ m B J N hb) (hkin : ‖kinetic (b r)‖ ≤ Meter.radius)
    (hband : N*(b r).2.1^2 ∈ Icc (2:ℝ) 64)
    (hK : Meter.LeadingBounds K) (hH : Meter.LeadingBounds H) (hKH : 2*K ≤ β*H)
    (hN : 6*H ≤ Tangent.Origin.root N^2)
    (hk₁ : 2*H^5 ≤ Tangent.Origin.root N^2) (hk₂ : H ≤ Tangent.Origin.root N^75)
    (hsz : Cubic.Feed.Scalar.RotatingSize N H K₀ A₀)
    (herr : h.RotatingRemainders (arcDirection b r l (σ • L)) L
      (Tangent.Radii.radius N M θ 0) (-(2*β)*M) N σ K₀ A₀) :
    ∀ {y : ℝ} (p₀ : g.Shot y), Real.log (Tangent.Radii.radius N M θ 0) ≤ y → y ≤ -(2*β)*M →
    let t := Tangent.Radii.radius N M θ 0
    |p₀.varianceRow h fr.around t (readingVelocity t (b r).2.1 (arcDirection b r l (σ • L)))/σ| ≤
      Cubic.Feed.Scalar.markPrice H/N := by
  let t := Tangent.Radii.radius N M θ 0
  let v := arcDirection b r l (σ • L)
  have hg := (hbase hi hx fr p).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    have hu : 64 ≤ N := by linarith only [hM,p.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed p hmass hs hL hsl (hj.trans he') (hM.trans he')
  have hy₀ : -M/100 ≤ -(2*β)*M := by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos]
  have hy₁ : -(2*β)*M ≤ -β*M := mul_le_mul_of_nonneg_right (by linarith only [q.beta]) g.pos.le
  let q₀ := g.strip_shot ((by linarith only [g.pos] : -M ≤ -M/100).trans hy₀) hy₁
  let q₁ := g.strip_shot ((by linarith only [g.pos] : -M ≤ -M/100).trans
    (hy₀.trans hy₁)) le_rfl
  have h₀ := d.first_mass fr.around p hn hb hi hx he hs hm hn₀ he₀ hR hN₀ hc q₁ hlaw fr hg' hsp
  have h₁ := (hbase hi hx fr p).start_mark (μ:=t^2*v.1) hn₀ hs hL hsl hband h₀
  have h₂ := d.rotating_variance fr.around p hn hb hi hx hs le_rfl q₀ hn₀ ha hl fr hf hg' hsp
    he₁ q₁ hm hy₀ hbase hkin hband hK hH.1 hKH hN herr
  intro y p₀ ht hy
  exact d.rotating_mark_inside fr.around p hn hb hi hx hs hy p₀ hn₀ ha hl fr hf hg' hsp
    he₁ q₁ he hm ht hkin hL hH hk₁ hk₂ hsz h₂ h₁

end Room
end Gauge
end Critical.Shield.Method.Vary

