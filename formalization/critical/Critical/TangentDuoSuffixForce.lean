import Critical.TangentDuoTaylorJoin

/-! On the final range the derivative of the zeroth mode need not be small.
Separate the exponentially discounted endpoint from the source bound. Use
the origin as the comparison matrix in the two signed momenta formula. -/
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 720000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


open LinearFlow.Meter TwoLoop.Return.Difference.Fourth

open TwoLoop TwoLoop.Return.Difference
open Tangent.Match (indices)
variable {J : Coordinates.Kinetic}
local notation "dir" => TwoLoop.Return.Difference.direction

variable {k : I} {d : ℂ} {Q G D : ℝ}



theorem Series.without_reference (h : Series μ a t V)
    (ht : radiusTime t ≤ 1) (hd : 0 ≤ D) (hm : Diagonal μ t V Q G)
    (hc : Directions μ a t V 0 D) (hr : Reflected μ a t V)
    {H : ℝ} (hp : ∀ k, Low k → ‖P μ a t V k‖ ≤ H) :
    ‖Match.project (force μ a t V)‖ ≤
      (128*Stay.traceMass*D + 2*edgePrice (radiusTime t) Q G 0) +
        1024*H*‖Match.project (paired μ V)‖ := by
  rw [← sub_zero (Match.project (force μ a t V)), ← smul_zero (speedAt μ a t V).re]
  apply finite_change
  intro i j
  let k := dir i j
  have hk : Low k := direction_bound i j
  have hb := (Complex.abs_re_le_norm _).trans (hp k hk)
  dsimp only
  rw [hr.response]
  have hp' := h.residual_mode (J:=0) ht hd hm hk (hc i j)
  rw [norm_zero] at hp'
  refine (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hp') ?_)
  rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
  have he := paired_bound μ V 0 i j
  rw [sub_zero] at he
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le_two) he
    (abs_nonneg _) (mul_nonneg zero_le_two ((abs_nonneg _).trans hb))).trans_eq (by ring)

variable {σ N M R r T K U : ℝ}

open Origin

def endMass (N σ U t T : ℝ) :=
  tangentSize (Origin.root N) σ + 4*(Real.exp (t-T)*(U*σ))

def matrixBudget (U R D : ℝ) :=
  128*Stay.traceMass*D + 9680 + 38720*U + 2048*(320*R+1)

theorem Wide.end_price (hw : Wide N)
    (ht : t ≤ T) (hu : 0 ≤ U) (hs : 0 ≤ σ) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hk : matrixBudget U R D ≤ K) {L : ℝ} (hl : 0 ≤ L) :
    128*Stay.traceMass*endSlope D N σ r T t 0 +
        2*edgePrice (radiusTime t) (meanSize (Origin.root N)) (endMass N σ U t T) 0 +
        1024*(2*(320*R+1)/N)*L ≤ endSlope K N σ r T t L := by
  let E := 1/N + Real.exp (r-t) + Real.exp ((t-T)/2)
  have hn := zero_lt_one.trans_le hw.1
  have ha : 1 ≤ Origin.root N := by linarith only [hw.2.1]
  have ha' := zero_lt_one.trans_le ha
  have h₀ : 0 ≤ E := by unfold E; positivity
  have h₁ : 1/N ≤ E := by unfold E; linarith only [Real.exp_pos (r-t), Real.exp_pos ((t-T)/2)]
  have h₂ : Real.exp (t-T) ≤ E :=
    (Real.exp_le_exp.mpr (by linarith only [ht] : t-T ≤ (t-T)/2)).trans
      (le_add_of_nonneg_left (by positivity))
  have h₃ : N ≤ Origin.root N ^ 105 := by
    calc
      _ = Origin.root N ^ 100 := (hundred hn).symm
      _ ≤ _ := pow_le_pow_right₀ ha (by decide)
  have h₄ : (1 / Origin.root N ^ 75) * (σ / Origin.root N ^ 30) ≤ σ * E := by
    rw [div_mul_div_comm, ← pow_add, one_mul, show 75+30=105 by decide]
    exact (div_le_div_of_nonneg_left hs hn h₃).trans
      ((div_eq_mul_one_div σ N).le.trans (mul_le_mul_of_nonneg_left h₁ hs))
  have h₅ : (1 / Origin.root N ^ 75)*(Real.exp (t-T)*(U*σ)) ≤ E*(U*σ) := by
    exact (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (one_le_pow₀ ha))).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity))
  have h₆ : 2*edgePrice (radiusTime t) (meanSize (Origin.root N)) (endMass N σ U t T) 0 ≤
      (9680+38720*U)*σ*E := by
    unfold edgePrice meanSize endMass tangentSize
    linarith only [h₄,h₅]
  have h₇ := Stay.traceMass_nonneg
  have h₈ : 2048*(320*R+1) ≤ K := by
    unfold matrixBudget at hk
    linarith only [hk,hu,mul_nonneg h₇ hd]
  have hv : 128*Stay.traceMass*D+(9680+38720*U) ≤ K := by
    unfold matrixBudget at hk
    linarith only [hk,hr]
  have hw' : 1024*(2*(320*R+1)/N)*L ≤ K/N*L :=
    mul_le_mul_of_nonneg_right ((mul_div_assoc _ _ _).symm.le.trans
      (div_le_div_of_nonneg_right (by linarith only [h₈]) hn.le)) hl
  have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv hs) h₀
  unfold endSlope
  change 128*Stay.traceMass*(D*σ*E+D/N*0) + _ + _ ≤ K*σ*E+_
  rw [mul_zero,add_zero]
  refine add_le_add ((add_le_add (le_refl _) h₆).trans ?_) hw'
  exact (by ring : 128*Stay.traceMass*(D*σ*E)+(9680+38720*U)*σ*E =
    (128*Stay.traceMass*D+(9680+38720*U))*σ*E).le.trans hp

end Critical.Tangent.Cubic.Feed

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSuffixForceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1120000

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


variable {H : ℝ} {w : Fast}
local notation "η" => Tangent.Origin.root N

include hw in
theorem PathProbes.damped_mass
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m)
    (hn₀ : Wide N)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hc : g.TerminalControl x e (C*σ))
    (q₁ : g.Shot (endTime)) (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel x)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ) :
    let t := Tangent.Radii.radius N M θ 0
    ∀ n ∈ Icc (g.grid.firstFace (Real.log t)) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
      z ∈ Icc (Real.log t) (endTime) →
      radiusTime z*‖Cubic.Feed.B law₀ (h.records t (readingVelocity t x.2.1 e) n z) 0‖ ≤
        Cubic.Feed.endMass N σ C z (endTime) := by
  intro t
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t
  have he' (n) (hn' : n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)))
      (z) (hz : z ∈ g.grid.arc n) (hu : z ∈ Ico r (endTime)) :
      Evidence law₀ (h.records t X n z) (radiusTime z) N σ := by
    obtain ⟨hk,_⟩ := duo_face g hr ht hn'.2
    exact he p hi hx h hw hs.le t X hk hz (hr.trans hu.1) hu.2
      (by rw [hv]; exact d.1 n hn' hk hz hu)
  have hz₀ : ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
      z ∈ Icc r (endTime) →
        Cubic.Feed.ZeroTest law₀ z (h.records t X n z) (tangentSize (Tangent.Origin.root N) σ) := by
    intro n hn' z hz hu
    refine h.zero_on_closed hw t X hr ht hn'.2 ?_ hz hu
    intro w hw' hw₀
    obtain ⟨U,hu₁,hu₂,_,ha,_⟩ := he' n hn' w hw' hw₀
    exact Cubic.Warm.zero_test hu₁ hu₂ (ha.trans (mul_le_mul_of_nonneg_left
      (hn₀.duo hs.le) (Alarm.Mass.pos w).le))
  have hm₀ : radiusTime (endTime)*‖h.massSignal t X (g.grid.firstFace (endTime)) (endTime)‖ ≤
      C*σ := by
    rw [show X = readingVelocity t x.2.1 e from rfl,
      h.signal_physical hw q₁ (p.pos (Nat.zero_le _))]
    exact hc h hw q₁
  obtain ⟨_,hD,_,h₂⟩ := hl
  have hfe : Cubic.Feed.fees g.grid.logPoint (h.massSignal t X)
      (g.grid.firstFace r) (g.grid.firstFace (endTime)) ≤ σ/N := by
    refine h₂ h X hi hx fr q₁ le_rfl hg' p.positive.le p.low hs.le ?_ ?_
    · rw [hv]
      exact hsp
    intro n hₙ hₖ
    rw [hv]
    exact hD h hₖ hw hg' hs.le hsp (d.2 n hₙ hₖ)
  intro n hn' z hz hu
  rw [← h.massSignal_norm hw t X (hn'.2.trans q₁.bound) z]
  have ha : 0 ≤ tangentSize (η) σ := by
    have hh : 0 < (η) := by linarith only [hn₀.2.1]
    unfold tangentSize
    positivity
  have hh : tangentSize (η) σ ≤ Cubic.Feed.endMass N σ C z (endTime) :=
    le_add_of_nonneg_right (by positivity)
  refine Cubic.Feed.discounted (F:=h.massFeed t X) g.grid.logPoint_mono q₁.arc (ha.trans hh)
    ?_ ?_ ((hfe.trans (hn₀.small_fee hs.le)).trans
      (div_le_div_of_nonneg_right hh (by norm_num))) hn' hz hu ?_
  · intro l hl z hz _
    exact h.massSignal_deriv hw hm t X (hl.2.trans q₁.bound) hz
  · intro l hl z hz hv'
    have hₗ := hl.2.trans q₁.bound
    apply (h.massFeed_price hw hm t X hₗ hz ha
      ((h.ordinary_mass t X hₗ hz hi hx p hR hN).trans hn₀.small_mean) (hz₀ l hl z hz hv')).trans
    exact add_le_add (div_le_div_of_nonneg_right hh (by norm_num)) le_rfl
  · refine (mul_le_mul_of_nonneg_left hm₀ (Real.exp_pos _).le).trans ?_
    unfold Cubic.Feed.endMass
    linarith only [ha]

open Cubic.Feed (endSlope endMass matrixBudget meanSize)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem suffix_force (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (p : Fit N M θ) (ht : y ≤ -β*M) (hm : MovingProbes m)
    (hn : Wide N) (he : Cubic.Feed.Early β M) (hσ : 0 ≤ σ) (hR : 0 ≤ R)
    (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hD : 0 ≤ D₀) (hK : matrixBudget C R D₀ ≤ K)
    (hb : radiusTime y*‖Cubic.Feed.B law₀ (h.records s₀ X j y) 0‖ ≤ endMass N σ C y (endTime))
    (hz : ∀ k, Low k → ‖Cubic.Feed.Z law₀ (h.records s₀ X j y) k -
        Cubic.Feed.Z law₀ (h.records s₀ X j y) 0‖ ≤ meanSize (η))
    (hr : Cubic.Feed.Reflected law₀ (Readout.reference h.data) y (h.records s₀ X j y))
    (hc : Cubic.Feed.Directions law₀ (Readout.reference h.data) y (h.records s₀ X j y)
      0 (endSlope D₀ N σ r (endTime) y 0)) :
    ‖h.kineticForce s₀ X j y‖ ≤ endSlope K N σ r (endTime) y ‖h.kineticTrace s₀ X j y‖ := by
  have hp := zero_lt_one.trans_le hn.1
  have hs := (he.small _ ht).trans (one_div_le_one_div_of_le hp p.low)
  have hs' := hs.trans ((div_le_one hp).mpr hn.1)
  have hd : Cubic.Feed.Diagonal law₀ y (h.records s₀ X j y) (meanSize (η))
      (endMass N σ C y (endTime)) := ⟨h.ordinary_mass s₀ X hj hy hi hx p hR hN,hz,hb⟩
  have hf := Cubic.Feed.series_of_active (h.active hj hy) (h.safe_meas hj)
    (h.finite_jet hw hj (forward s₀ x.2.1 X)) (h.records_balanced hm s₀ X hj hy)
  exact (hf.without_reference hs' (by unfold endSlope; positivity) hd hc hr
    (fun _ hk => hd.sharp hs (hn.small_mean.trans (by norm_num))
      (h.ordinary_sharp s₀ X hj hy hi hx p hR) hk (Readout.reference h.data))).trans
        (hn.end_price ht hC hσ hR hD hK (norm_nonneg _))

end Room
end Gauge
end Critical.Shield.Method.Vary
