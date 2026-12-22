import Critical.TangentDuoSuffixOrdinary
import Critical.TangentDuoSuffixForce

/-! A condition involving the second and third centered moments in the
open interval. The marked zero mode is normalized by the trial size.
The terminal point is recovered on the last incoming face. -/
noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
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



def transverse (μ : Measure Ω) (V : Channels Ω) (k l : I) :=
  (marked μ V k l - marked μ V 0 l) + (marked μ V (-k) l - marked μ V 0 l)

def Bends (μ : Measure Ω) (t : ℝ) (V : Channels Ω) (D : ℝ) : Prop :=
  ∀ i j : Fin 4, ∀ l, damping (radiusTime t) l * ‖transverse μ V (dir i j) l‖ ≤
    D * weight (radiusTime t) l

theorem Bends.directions (hb : Bends μ t V D) : Directions μ a t V 0 D := by
  intro i j k l
  have he : metricSymbol 0 k = 0 := by
    have hu : Low k := direction_bound i j
    apply norm_le_zero_iff.mp
    simpa only [norm_zero,mul_zero,Complex.norm_real] using hu.symbol 0
  rw [contrast,he]
  simpa only [gap,Complex.ofReal_zero,mul_zero,zero_mul,add_zero] using hb i j l

variable {N σ r T R K : ℝ}

theorem Bends.left {Y : ℝ → Channels Ω}
    (hc : ∀ k l, ContinuousAt (fun u => d2 μ (Y u k l) (Y u l k)) t)
    (hy : ∀ᶠ u in 𝓝[<] t, Bends μ u (Y u) (endSlope D N σ r T u 0)) :
    Bends μ t (Y t) (endSlope D N σ r T t 0) := by
  intro i j l
  let k := dir i j
  have hd : ContinuousAt (fun u => transverse μ (Y u) k l) t :=
    ((hc k l).sub (hc 0 l)).add ((hc (-k) l).sub (hc 0 l))
  have h₁ : ContinuousAt (fun u => damping (radiusTime u) l * ‖transverse μ (Y u) k l‖) t := by
    refine ContinuousAt.mul ?_ hd.norm
    unfold damping radiusTime
    fun_prop
  have h₂ : ContinuousAt (fun u => endSlope D N σ r T u 0 * weight (radiusTime u) l) t := by
    unfold weight warmWeight radiusTime endSlope
    fun_prop
  exact le_of_tendsto_of_tendsto h₁.continuousWithinAt h₂.continuousWithinAt
    (hy.mono fun _ hu => hu i j l)

namespace Scalar

def perturbation (μ : Measure Ω) (a : RealAxis.HeatSymbol) (t : ℝ) (V : Channels Ω) (σ : ℝ) :=
  (rotation a t (variation μ V) 0 0 + 4*coeff a t 0*plain μ V 0 0*B μ V 0).re/σ

theorem recover (hp : (P μ a t V 0).im = 0) :
    response μ a t V σ = perturbation μ a t V σ +
      4*(P μ a t V 0).re*mark μ V σ := by
  unfold response perturbation mark vertex
  rw [show rotation a t (variation μ V) 0 0 +
      4*coeff a t 0*(marked μ V 0 0*Z μ V 0+plain μ V 0 0*B μ V 0) =
      (rotation a t (variation μ V) 0 0 + 4*coeff a t 0*plain μ V 0 0*B μ V 0) +
      (4:ℂ)*P μ a t V 0*marked μ V 0 0 by unfold P; ring]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,hp]
  ring

theorem recovered_bound (hN : 0 < N) (hR : 0 ≤ R) (hK : D+8*(320*R+1) ≤ K)
    (h₀ : radiusTime t*‖Z μ V 0‖ ≤ 320*R/N) (hp : (P μ a t V 0).im = 0)
    (hr : |perturbation μ a t V σ| ≤ endSlope D N (1/N) r T t |mark μ V σ|) :
    |response μ a t V σ| ≤ endSlope K N (1/N) r T t |mark μ V σ| := by
  have hg : |(P μ a t V 0).re| ≤ 2*(320*R/N) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [P,norm_mul]
    exact (mul_le_mul_of_nonneg_right (coeff_bound a t 0) (norm_nonneg _)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h₀ zero_le_two))
  rw [recover hp]
  have hc : |4*(P μ a t V 0).re*mark μ V σ| ≤ 4*(2*(320*R/N))*|mark μ V σ| := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
      (by norm_num : (0:ℝ) ≤ 4)) (abs_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add hr hc).trans ?_)
  have he : D ≤ K := by linarith only [hR,hK]
  have hv : D/N + 4*(2*(320*R/N)) ≤ K/N := by
    rw [show D/N + 4*(2*(320*R/N)) = (D+8*(320*R))/N by ring]
    exact div_le_div_of_nonneg_right (by linarith only [hK]) hN.le
  unfold endSlope
  rw [add_assoc, ← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by positivity)) (by positivity)) (mul_le_mul_of_nonneg_right hv (abs_nonneg _))

end Scalar

end Critical.Tangent.Cubic.Feed

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSuffixRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Cubic.Feed (Bends endSlope matrixBudget)

def TailTests (h : g.Room (-M,x,0)) (e : State) (s₀ N σ Q : ℝ) : Prop :=
  let X := readingVelocity s₀ x.2.1 e
  let r := -(2*β)*M
  let V := h.records s₀ X
  ∀ n ∈ Icc (g.grid.firstFace r) (g.grid.firstFace (endTime)), ∀ z ∈ g.grid.arc n,
    z ∈ Ico r (endTime) →
      Bends law₀ z (V n z) (endSlope Q N σ r (endTime) z 0) ∧
      |Cubic.Feed.Scalar.perturbation law₀ (Readout.reference h.data) z (V n z) σ| ≤
        endSlope Q N (1/N) r (endTime) z |Cubic.Feed.Scalar.mark law₀ (V n z) σ|

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include hw in
theorem bends_limit (s₀ : ℝ) (X : Bloc) (hj : j ≤ g.grid.k) (hy : y ∈ g.grid.arc j)
    (hc : ∀ᶠ t in 𝓝[<] y, Bends law₀ t (h.records s₀ X j t) (endSlope D₀ N σ r T t 0)) :
    Bends law₀ y (h.records s₀ X j y) (endSlope D₀ N σ r T y 0) := by
  apply Bends.left _ hc
  intro k l
  let v := forward s₀ x.2.1 X
  obtain ⟨_,Y,he,hu⟩ := (h.active hj hy).representative v.2.1
    (h.safe_meas hj) (h.finite_jet hw hj v)
  have heq : (fun t => Cubic.d2 law₀ (h.records s₀ X j t k l) (h.records s₀ X j t l k)) =
      (fun t => Cubic.d2 law₀ (Y t k l) (Y t l k)) :=
    funext fun t => (hu t k l).second (hu t l k)
  rw [heq]
  exact ((he.rows k l).double (he.rows l k)).derivative.continuousAt

include hw in
theorem PathProbes.tail_rates
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (he : EvidenceLift W φ m B J R f d₀ N) (hs : 0 < σ)
    (hm : MovingProbes m)
    (hn₀ : Wide N)
    (hR : 0 ≤ R) (hN : 320*R ≤ Tangent.Origin.root N)
    (hC : 0 ≤ C) (hc : g.TerminalControl x e (C*σ))
    (q₁ : g.Shot (endTime)) (hl : BackLaw W φ m B f d₀ M) (fr : g.FreeLevel x)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (hz : WholeModes W φ m B J R N) (hD : 0 ≤ D₀)
    (hK : matrixBudget C R D₀ ≤ K) (hK' : D₀+8*(320*R+1) ≤ K)
    (htest : h.TailTests e (Tangent.Radii.radius N M θ 0) N σ D₀) :
    h.EndRates e (Tangent.Radii.radius N M θ 0) N σ K := by
  let s₀ := Tangent.Radii.radius N M θ 0
  let X := readingVelocity s₀ x.2.1 e
  let r := -(2*β)*M
  have hr : Real.log s₀ ≤ r :=
    (first_early p).trans (by unfold r; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have ht : r < endTime := by unfold r; linarith only [mul_pos q.beta g.pos]
  have hr' := (duo_start p hn).trans hr
  have hi₀ := g.grid.first_le (hr.trans (g.strip_shot hr' ht.le).arc.2)
  have hm₀ := d.damped_mass hw p hn hb hi hx he hs hm hn₀ hR hN hC hc q₁ hl fr hg' hsp
  intro n hn' t ht' hu
  obtain ⟨hk,h₀⟩ := duo_face g hr' ht hn'.2
  obtain ⟨hm₁,hm₂⟩ := hz p hi hx h s₀ X hk ht'
  refine ⟨?_,fun hlt => ?_⟩
  · have h₁ := hm₀ n ⟨hi₀.trans hn'.1,hn'.2⟩ t ht' ⟨hr.trans hu.1,hu.2⟩
    refine h.suffix_force hw s₀ X hk.le ht' hi hx p hu.2 hm hn₀ he₁ hs.le hR hN
      hC hD hK h₁ hm₁ hm₂ (Bends.directions ?_)
    rcases hu.2.eq_or_lt with heq|hlt
    · subst t
      refine h.bends_limit hw s₀ X hk.le ht' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (le_mem_nhds ht),
        mem_nhdsWithin_of_mem_nhds (le_mem_nhds h₀),self_mem_nhdsWithin]
        with t h₁ h₂ h₃
      have hu' : t < endTime := h₃
      exact (htest n hn' t ⟨h₂,hu'.le.trans ht'.2⟩ ⟨h₁,hu'⟩).1
    exact (htest n hn' t ht' ⟨hu.1,hlt⟩).1
  exact Cubic.Feed.Scalar.recovered_bound (zero_lt_one.trans_le hn₀.1) hR hK'
    (h.ordinary_sharp s₀ X hk.le ht' hi hx p hR) (hm₂ 0).2
    (htest n hn' t ht' ⟨hu.1,hlt⟩).2

end Room
end Gauge
end Critical.Shield.Method.Vary
