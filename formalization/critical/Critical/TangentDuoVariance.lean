import Critical.TangentDuoClock
import Critical.TangentDuoKinetic

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoVarianceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {H : ℝ}

include hw in
theorem PathProbes.mark_inside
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
    (hk₁ : 2*K^5 ≤ Tangent.Origin.root N^2) (hk₂ : K ≤ Tangent.Origin.root N^75)
    (hB : h.VarianceBand e L (Tangent.Radii.radius N M θ 0) (-(2*β)*M) N σ K)
    (hi₀ : let t := Tangent.Radii.radius N M θ 0
      |(g.scheduled p hb (Nat.zero_le _)).varianceRow h hw t (readingVelocity t x.2.1 e)/σ| ≤ 2000000/N) :
    let t := Tangent.Radii.radius N M θ 0
    |q₀.varianceRow h hw t (readingVelocity t x.2.1 e)/σ| ≤ Cubic.Feed.Scalar.markPrice K/N := by
  intro t
  let c₀ := Meter.leading (kinetic x)
  let d₁ := Meter.leadingMark (kinetic x) L
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t

  have hy' : y < endTime := hy.trans_lt (mul_lt_mul_of_pos_right
    (by linarith only [q.beta]) g.pos)
  have hk := g.grid.first_le (hy'.le.trans q₁.arc.2)
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let V := h.records t X
  let b₁ n z := Cubic.Feed.Scalar.base law₀ (V n z)
  let v₁ n z := Cubic.Feed.Scalar.mark law₀ (V n z) σ
  have ht₀ := g.strip_shot (show -M ≤ -(2*β)*M from
    hr.trans (hstart.trans hy)) (show -(2*β)*M ≤ endTime from
      mul_le_mul_of_nonneg_right (by linarith only [q.beta]) g.pos.le)
  have ht₁ := g.grid.first_le (hy.trans ht₀.arc.2)
  have h₀ : |v₁ i r| ≤ 2000000/N := by
    change |Cubic.Feed.Scalar.mark law₀ (h.records t X (g.grid.firstFace r) r) σ| ≤ _
    rw [((g.scheduled p hb (Nat.zero_le _)).scalar_start h hw t σ X).2]
    exact hi₀
  have ha₀ : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Feed.Scalar.Range K N c₀ d₁ (b₁ n z) ∧
        Cubic.Feed.Scalar.Errors law₀ (Readout.reference h.data) (V n z) σ N c₀ d₁ r z) := by
    intro n hₙ z hz hu
    obtain ⟨hlo,_,herr⟩ := hB n ⟨hₙ.1,hₙ.2.trans ht₁⟩ z hz ⟨hu.1,hu.2.trans hy⟩
    exact ⟨hK.range hkin hL (zero_lt_one.trans_le hn₀.1) hlo,herr⟩
  have hm₀ := g.grid.logPoint_mono
  have hp := (g.scheduled p hb (Nat.zero_le _)).arc
  have hij := g.grid.first_le (hstart.trans q₀.arc.2)
  have he' : Cubic.Feed.Each g.grid.logPoint i j r y (fun n z =>
      Cubic.Feed.Scalar.Riccati K N c₀ d₁ r (b₁ n) (v₁ n) z ∧
      |v₁ n z| ≤ 1/Tangent.Origin.root N^25) := by
    intro n hₙ z hz hu
    have hc := hₙ.2.trans hk
    obtain ⟨hl,_⟩ := duo_face g hr ht hc
    have hw₁ : z ∈ Ico r (endTime) := ⟨hu.1,hu.2.trans_lt hy'⟩
    have hu₀ : h.DuoProbe hl.le hz (forward t x.2.1 X) N σ f d₀ := by
      rw [hv]
      exact d.1 n ⟨hₙ.1,hc⟩ hl hz hw₁
    obtain ⟨U,hU,hV,hC,_⟩ := he p hi hx h hw hs.le t X hl hz (hr.trans hu.1) hw₁.2 hu₀
    have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (V n) :=
      Cubic.Feed.loops_of_active (h.active hl.le hz) (h.safe_meas hl.le)
        (h.finite_jet hw hl.le (forward t x.2.1 X)) (h.records_balanced hm t X hl.le hz)
    obtain ⟨hx₀,he₀⟩ := ha₀ n hₙ z hz hu
    exact ⟨Cubic.Feed.Scalar.riccati hs₀ hx₀ he₀,Cubic.Feed.Scalar.small hC hU hV hn₀ hs⟩
  have hu₀ : y ≤ 0 := hy'.le.trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr q.beta.le) g.pos.le)
  have hr₀ : -3*N ≤ r := by linarith only [hr,p.high,g.pos]
  obtain ⟨hc,hch⟩ := d.changes hw p hn hb hi hx hs hy q₀ hn₀ ha hl fr hf hg' hsp he₁ q₁
  have hu : N*b₁ j y ≤ K :=
    (hB j ⟨hij,ht₁⟩ y q₀.arc ⟨hstart,hy⟩).2.1
  rw [← (q₀.scalar_start h hw t σ X).2]
  refine Cubic.Feed.Scalar.mark_terminal (B:=b₁) (V:=v₁) (d:=c₀) (e:=d₁)
    hm₀ hp q₀.arc hij hstart hn₀ hk₁ hr₀ hu₀ h₀
    (fun n hₙ z hz hu => (he' n hₙ z hz hu).1) ?_ hu (hK.2 _ hkin).1
  refine Cubic.Feed.Scalar.charges hm₀ hp q₀.arc hn₀ hk₂ hc ?_ hch
  intro n hₙ z hz hu
  obtain ⟨hh,ht₀⟩ := he' n hₙ z hz hu
  exact ⟨hh.1,ht₀⟩


/-- The measured covariance of the unnormalised path follows from the
scalar error bounds on the full comparison interval. -/
theorem PathProbes.marked_until {h : g.Room (-M,b r,0)}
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
    (herr : h.ScalarRemainders (arcDirection b r l (σ • L)) L
      (Tangent.Radii.radius N M θ 0) (-(2*β)*M) N σ) :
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
  have h₂ := d.variance fr.around p hn hb hi hx hs le_rfl q₀ hn₀ ha hl fr hf hg' hsp
    he₁ q₁ hm hy₀ hbase hkin hband hK hH.1 hKH hN herr
  intro y p₀ ht hy
  exact d.mark_inside fr.around p hn hb hi hx hs hy p₀ hn₀ ha hl fr hf hg' hsp
    he₁ q₁ he hm ht hkin hL hH hk₁ hk₂ h₂ h₁

end Room

open Cubic.Feed.Scalar (markPrice)

/-- Convert a measured covariance mark to the allowance in a stationary
step, keeping the scale factor used by the point recurrence. -/
theorem axis_covariance (p : Tangent.Budget) {H v : ℝ} (hN : 1 ≤ N) (hs : 0 < σ)
    (hC : 1 ≤ p.C) (hK : 100*p.C*markPrice H ≤ N^(1/50:ℝ))
    (hR : p.R ≤ Real.sqrt N) (hg : 1 ≤ p.g*Real.sqrt N)
    (h : |v/σ| ≤ markPrice H/N) :
    p.R*(|v|/p.g) ≤ p.slack (N^(1/50:ℝ)*σ) := by
  have hn := zero_lt_one.trans_le hN
  have hc := zero_lt_one.trans_le hC
  have hp := p.coupling
  rw [abs_div,abs_of_pos hs,div_le_iff₀ hs] at h
  have hd : p.R/p.g ≤ N := by
    rw [div_le_iff₀ hp]
    refine hR.trans ?_
    have ht := mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg N)
    rw [one_mul,mul_assoc,Real.mul_self_sqrt hn.le,mul_comm p.g] at ht
    exact ht
  calc
    _ = (p.R/p.g)*|v| := by ring
    _ ≤ N*(markPrice H/N*σ) := mul_le_mul hd h (abs_nonneg _) hn.le
    _ = markPrice H*σ := by field_simp
    _ ≤ _ := by
      rw [Budget.slack,le_div_iff₀ (by positivity : 0 < 100*p.C)]
      linarith only [mul_le_mul_of_nonneg_right hK hs.le]

local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H : ℝ} {e : State}
theorem Board.early_covariance (d : Board g (-M,x,0) N θ M₀)
    {p : Tangent.Budget} (hj : p.J = endIndex) (hp : 1 ≤ p.C)
    (hr : Regime C N θ) (hs : 0 < σ)
    (hK : 100*p.C*markPrice H ≤ N^(1/50:ℝ))
    (hR : p.R ≤ Real.sqrt N) (hg : 1 ≤ p.g*Real.sqrt N)
    (hf : ∀ {y : ℝ} (s₀ : g.Shot y), Real.log (r₀) ≤ y → y ≤ -(2*β)*M →
      |s₀.varianceRow d.room.self_of_nhds d.room (r₀)
        (readingVelocity (r₀) x.2.1 e)/σ| ≤ markPrice H/N) :
    ∀ i < p.J, p.R*(|d.physicalReadings.b i (readingVelocity (r₀) x.2.1 e)|/p.g) ≤
      p.slack (N^(1/50:ℝ)*σ) := by
  rw [hj]
  intro i hi
  have ht := axis_radius_range d.fit hr d.small hi.le
  simp only [Board.physicalReadings,measurements,min_eq_left hi.le]
  exact axis_covariance p d.fit.positive.le hs hp hK hR hg
    (hf (g.scheduled d.fit d.small hi.le) ht.1 ht.2)

end Gauge
end Critical.Shield.Method.Vary
