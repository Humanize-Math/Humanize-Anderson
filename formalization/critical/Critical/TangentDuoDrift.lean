import Critical.TangentDuoRange
import Critical.TransitArcGainEstimate

/-! A bound for the last part of the trajectory. The velocity may have a
transient at each end of the interval. Its pointwise size need not be of the
same order as the derivative in the middle. -/
noncomputable section
namespace Critical.Tangent.Cubic.Feed

open Set
set_option maxHeartbeats 620000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {tick : ℕ → ℝ} {Y F : ℕ → ℝ → E} {i j : ℕ} {r y T K N H : ℝ}

def endPrice (K U : ℝ) : ℝ := 4*(U+6*K+4)*Real.exp (6*K)

/-- A bound for the integral of a derivative with two boundary terms. -/
def endSlope (K N H r T u x : ℝ) : ℝ :=
  K*H*(1/N + Real.exp (r-u) + Real.exp ((u-T)/2)) + K/N*x

theorem end_estimate (hm : Monotone tick) (hk : 0 ≤ K) (hn : 0 < N)
    (hh : 0 ≤ H) {U : ℝ} (hu : 0 ≤ U)
    (hi : r ∈ Icc (tick i) (tick (i+1))) (hj : y ∈ Icc (tick j) (tick (j+1)))
    (hij : i ≤ j) (hr : r ≤ y) (ht : y ≤ T) (hlen : y-r ≤ 3*N)
    (h₀ : ‖Y i r‖ ≤ U*H)
    (hf : Each tick i j r y (fun n u => HasDerivAt (Y n) (F n u) u ∧
      ‖F n u‖ ≤ endSlope K N H r T u ‖Y n u‖))
    (hY : jumps tick Y i j ≤ H) :
    ‖Y j y‖ ≤ endPrice K U*H := by
  let D := fun z : ℝ => K*H*(z/N - Real.exp (r-z) + 2*Real.exp ((z-T)/2))
  let G := fun z : ℝ => K*H*(1/N + Real.exp (r-z) + Real.exp ((z-T)/2))
  have hd (z : ℝ) : HasDerivAt D (G z) z := by
    have hg := hasDerivAt_id' z
    have hv := (((hg.div_const N).sub (hg.const_sub r).exp).add
      (((hg.sub_const T).div_const 2).exp.const_mul 2)).const_mul (K*H)
    exact hv.congr_deriv (by unfold G;ring)
  have he : ‖Y j y - 0‖ ≤
      4*((U+6*K+4)*H)*amplify (K/N) r y := by
    refine gain_estimate (Y:=Y) (F:=F) (U:=fun _ _ => 0) (W:=fun _ _ => 0)
      hm (div_nonneg hk hn.le) hi hj hij hr hd ?_ hY ?_ ?_ ?_
    · intro n hn' t hs hrt
      obtain ⟨h₁,h₂⟩ := hf n hn' t hs hrt
      rw [sub_zero,sub_zero,norm_zero]
      exact ⟨h₁,hasDerivAt_const _ _,h₂,hh⟩
    · simpa only [jumps,sub_self,norm_zero,Finset.sum_const_zero] using hh
    · rw [sub_zero]
      exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith only [hk]) hh)
    intro z hz
    have h₁ : z/N-r/N ≤ 3 := by
      rw [←sub_div,div_le_iff₀ hn]
      linarith only [hlen,hz.2]
    have h₂ : Real.exp ((z-T)/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz.2.trans ht)) zero_le_two)
    have h₃ : D z-D r ≤ K*H*6 := by
      unfold D
      rw [←mul_sub,sub_self,Real.exp_zero]
      exact mul_le_mul_of_nonneg_left (by
        linarith only [h₁,h₂,Real.exp_pos (r-z),Real.exp_pos ((r-T)/2)]) (by positivity)
    linarith only [h₃,mul_nonneg hu hh]
  rw [sub_zero] at he
  have ha : amplify (K/N) r y ≤ Real.exp (6*K) := by
    rw [amplify,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_left hlen
      (by positivity : 0 ≤ 2*(K/N))).trans_eq (by field_simp;ring)
  exact he.trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq (by unfold endPrice; ring))

theorem mark_sum {V B : ℕ → ℝ → ℝ} (hn : 1 ≤ N)
    (hc : ((Finset.Ico i j).card:ℝ) ≤ N^2/8) (hs : Scalar.Changes tick i j B V N) :
    jumps tick V i j ≤ 1/N := by
  have hp := zero_lt_one.trans_le hn
  calc
    _ ≤ ∑ _n ∈ Finset.Ico i j, 1/N^9 := by
      apply Finset.sum_le_sum
      intro n hn'
      rw [Real.norm_eq_abs]
      exact (hs n (Finset.mem_Ico.mp hn')).2
    _ = ((Finset.Ico i j).card:ℝ)*(1/N^9) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ N^2*(1/N^9) :=
      mul_le_mul_of_nonneg_right (hc.trans (div_le_self (sq_nonneg _) (by norm_num))) (by positivity)
    _ = 1/N^7 := by field_simp;ring
    _ ≤ _ := one_div_le_one_div_of_le hp (le_self_pow₀ hn (by decide : (7:ℕ) ≠ 0))

end Critical.Tangent.Cubic.Feed

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoDriftInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 550000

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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem variance_scale (h : g.Room (-M,x,0)) (p₀ : g.Shot y) (e : State)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    p₀.varianceRow h hw t (readingVelocity t x.2.1 e) =
      p₀.varianceRow h hw a (readingVelocity a x.2.1 e) := by
  rw [← div_one (p₀.varianceRow h hw t (readingVelocity t x.2.1 e)),
    ← div_one (p₀.varianceRow h hw a (readingVelocity a x.2.1 e))]
  rw [← (p₀.scalar_start h hw t 1 _).2,← (p₀.scalar_start h hw a 1 _).2,
    p₀.records_eq,p₀.records_eq,← h.terminal_slots p₀ ht,← h.terminal_slots p₀ ha]

include hw in
theorem PathProbes.changes_before
    (d : h.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀)
    (p : Fit N M θ) (hn : 100 ≤ Real.log N) (hb : β ≤ 1/100000000)
    (hi : MeanPath.Interior (g.sample x) P R u) (hx : Trajectory.Body.Safe β J M x)
    (hs : 0 < σ)
    (hy' : y ≤ endTime) (q₀ : g.Shot y)
    (hn₀ : Wide N) (ha : TurnPrices W φ m B J R f d₀ N)
    (hl : TurnLaw W φ m B f d₀ M) (fr : g.FreeLevel x) (hf : 0 < f)
    (hg' : ‖x.2.1‖ ≤ 1) (hsp : ‖((0:ℝ),e,(0:State))‖ ≤ Real.exp (7*M)*σ)
    (he₁ : Cubic.Feed.Early β M) (q₁ : g.Shot (endTime)) :
    let t := Tangent.Radii.radius N M θ 0
    let V := h.records t (readingVelocity t x.2.1 e)
    let i := g.grid.firstFace (Real.log t)
    let k := g.grid.firstFace y
    ((Finset.Ico i k).card:ℝ) ≤ N^2/8 ∧
      Cubic.Feed.Scalar.Changes g.grid.logPoint i k
        (fun n z => Cubic.Feed.Scalar.base law₀ (V n z))
        (fun n z => Cubic.Feed.Scalar.mark law₀ (V n z) σ) N := by
  dsimp only
  let t := Tangent.Radii.radius N M θ 0
  let X := readingVelocity t x.2.1 e
  have hr : -M ≤ Real.log t := duo_start p hn
  have ht : Real.log t < endTime := (first_early p).trans_lt
    (by linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hg : 0 < x.2.1 := h.data.g_positive.trans_eq (values h.pos x h.inside).2.1
  have hv : forward t x.2.1 X = (0,e,0) := reading_forward (p.pos (Nat.zero_le _)) hg e
  let r := Real.log t

  have hk := g.grid.first_le (hy'.trans q₁.arc.2)
  let i := g.grid.firstFace r
  let j := g.grid.firstFace y
  let v := forward t x.2.1 X
  obtain ⟨D,hmatch,_,hprice⟩ := hl
  have hm : ∀ l ∈ Ico i j, ∀ h₀ : l < g.grid.k, h.MatchedSwitch h₀ v σ f D := by
    intro l hl h₀
    unfold v
    rw [hv]
    exact hmatch h h₀ hw hg' hs.le hsp (d.2 l ⟨hl.1,hl.2.trans_le hk⟩ h₀)
  have hc : ((Finset.Ico i j).card:ℝ) ≤ N^2/8 := by
    rw [Nat.card_Ico]
    have h₀ := (Nat.cast_le.mpr ((Nat.sub_le j i).trans q₀.bound)).trans g.grid.count
    refine h₀.trans ?_
    have hN := zero_lt_one.trans p.positive
    linarith only [mul_le_mul_of_nonneg_right ha.2.2.2 g.pos.le,
      mul_le_mul_of_nonneg_left p.high hN.le,sq_nonneg N]
  refine ⟨hc,?_⟩
  intro n hn'
  have hu : n+1 ≤ g.grid.firstFace (endTime) := (show n+1 ≤ j from hn'.2).trans hk
  obtain ⟨hk₀,he₀⟩ := duo_face g hr ht hu
  let z := g.grid.logPoint (n+1)
  have hz : r ≤ z := (g.scheduled p hb (Nat.zero_le _)).arc.2.trans
    (g.grid.logPoint_mono (Nat.succ_le_succ hn'.1))
  have hsmall := (he₁.small z he₀.le).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans p.positive) p.low)
  have hright : n < g.grid.k := Nat.lt_of_succ_lt hk₀
  refine h.scalar_switch hw hi hx fr p hs hn₀ hf ha hprice q₀ hy' t X hn'.2 hk₀
    (hm n hn' hright) (hr.trans hz) he₀ (hn₀.reach_one (Alarm.Mass.pos z) hsmall).2 ?_ ?_
  · rw [hv]
    exact d.1 n ⟨hn'.1,(Nat.le_succ n).trans hu⟩ hright (g.grid.arc_right n) ⟨hz,he₀⟩
  rw [hv]
  exact d.1 (n+1) ⟨hn'.1.trans (Nat.le_succ n),hu⟩ hk₀ (g.grid.arc_left (n+1)) ⟨hz,he₀⟩


/-- The extra bounds for the last part of the actual course concern only
the two derivatives. They allow a bounded end correction and do not involve
any approximation error at the initial scale. -/
def EndRates (h : g.Room (-M,x,0)) (e : State) (s₀ N σ K : ℝ) : Prop :=
  let X := readingVelocity s₀ x.2.1 e
  let r := -(2*β)*M
  let V := h.records s₀ X
  Cubic.Feed.Each g.grid.logPoint (g.grid.firstFace r) (g.grid.firstFace (endTime)) r (endTime)
    (fun n t =>
      ‖h.kineticForce s₀ X n t‖ ≤ Cubic.Feed.endSlope K N σ r (endTime) t
        ‖h.kineticTrace s₀ X n t‖ ∧
      (t < (endTime) →
        |Cubic.Feed.Scalar.response law₀ (Readout.reference h.data) t (V n t) σ| ≤
          Cubic.Feed.endSlope K N (1/N) r (endTime) t |Cubic.Feed.Scalar.mark law₀ (V n t) σ|))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem EndRates.covariance
    (he : h.EndRates e (Tangent.Radii.radius N M θ 0) N σ K)
    (p : Fit N M θ) (hm : MovingProbes m)
    (hK : 0 ≤ K) {U : ℝ} (hU : 0 ≤ U) (hb : β ≤ 1/100000000)
    (q₀ : g.Shot (-(2*β)*M)) (q₁ : g.Shot (endTime)) (q₂ : g.Shot y)
    (hy : -(2*β)*M ≤ y) (ht : y < (endTime))
    (h₀ : let t := Tangent.Radii.radius N M θ 0
      |q₀.varianceRow h hw t (readingVelocity t x.2.1 e)/σ| ≤ U/N)
    (h₁ : let t := Tangent.Radii.radius N M θ 0
          let V := h.records t (readingVelocity t x.2.1 e)
          Cubic.jumps g.grid.logPoint (fun n z => Cubic.Feed.Scalar.mark law₀ (V n z) σ)
            (g.grid.firstFace (Real.log t)) (g.grid.firstFace y) ≤ 1/N) :
    let t := Tangent.Radii.radius N M θ 0
    |q₂.varianceRow h hw t (readingVelocity t x.2.1 e)/σ| ≤ Cubic.Feed.endPrice K U/N := by
  intro t
  let r := -(2*β)*M
  let X := readingVelocity t x.2.1 e
  let V := h.records t X
  let Z := fun n u => Cubic.Feed.Scalar.mark law₀ (V n u) σ
  have hn := zero_lt_one.trans p.positive
  have hstart : Real.log t ≤ r :=
    (first_early p).trans (by unfold r; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hi := g.grid.first_le (hstart.trans q₀.arc.2)
  have hj := g.grid.first_le (hy.trans q₂.arc.2)
  have hk := g.grid.first_le (ht.le.trans q₁.arc.2)
  have hlen : y-r ≤ 3*N := by
    unfold r
    linarith only [ht,p.high,g.pos,mul_le_mul_of_nonneg_right hb g.pos.le]
  have h₀' : ‖Z (g.grid.firstFace r) r‖ ≤ U*(1/N) := by
    rw [mul_one_div,Real.norm_eq_abs]
    change |Cubic.Feed.Scalar.mark law₀ (h.records t X (g.grid.firstFace r) r) σ| ≤ _
    rw [(q₀.scalar_start h hw t σ X).2]
    exact h₀
  have h₁' : Cubic.jumps g.grid.logPoint Z (g.grid.firstFace r) (g.grid.firstFace y) ≤ 1/N := by
    refine le_trans ?_ h₁
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro n hn'
    exact Finset.mem_Ico.mpr ⟨hi.trans (Finset.mem_Ico.mp hn').1,(Finset.mem_Ico.mp hn').2⟩
  rw [← (q₂.scalar_start h hw t σ X).2,← Real.norm_eq_abs,←mul_one_div (Cubic.Feed.endPrice K U)]
  refine Cubic.Feed.end_estimate (Y:=Z) (F:=fun n u =>
      Cubic.Feed.Scalar.response law₀ (Readout.reference h.data) u (V n u) σ)
    g.grid.logPoint_mono hK hn (by positivity) hU q₀.arc q₂.arc hj hy ht.le hlen h₀' ?_ h₁'
  intro n hn' z hz hu
  have hl := hn'.2.trans q₂.bound
  have hs₀ : Cubic.Feed.Loops law₀ (Readout.reference h.data) z (V n) :=
    Cubic.Feed.loops_of_active (h.active hl hz) (h.safe_meas hl)
      (h.finite_jet hw hl (forward t x.2.1 X)) (h.records_balanced hm t X hl hz)
  refine ⟨Cubic.Feed.Scalar.mark_deriv hs₀ σ,?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact (he n ⟨hn'.1,hn'.2.trans hk⟩ z hz ⟨hu.1,hu.2.trans ht.le⟩).2 (hu.2.trans_lt ht)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem EndRates.kinetic
    (he : h.EndRates e (Tangent.Radii.radius N M θ 0) N σ K)
    (p : Fit N M θ) (hm : MovingProbes m)
    (hK : 0 ≤ K) (hs : 0 ≤ σ) (hb : β ≤ 1/100000000)
    (q₀ : g.Shot (-(2*β)*M)) (q₁ : g.Shot (endTime)) (q₂ : g.Shot y)
    (hy : -(2*β)*M ≤ y) (ht : y ≤ (endTime))
    (h₀ : let t := Tangent.Radii.radius N M θ 0
      ‖q₀.kineticRow h hw t (readingVelocity t x.2.1 e)‖ ≤ 2*σ)
    (h₁ : let t := Tangent.Radii.radius N M θ 0
          Cubic.jumps g.grid.logPoint (h.kineticTrace t (readingVelocity t x.2.1 e))
            (g.grid.firstFace (Real.log t)) (g.grid.firstFace (endTime)) ≤ σ) :
    let t := Tangent.Radii.radius N M θ 0
    ‖q₂.kineticRow h hw t (readingVelocity t x.2.1 e)‖ ≤ Cubic.Feed.endPrice K 2*σ := by
  intro t
  let r := -(2*β)*M
  let X := readingVelocity t x.2.1 e
  have hn := zero_lt_one.trans p.positive
  have hstart : Real.log t ≤ r :=
    (first_early p).trans (by unfold r; linarith only [mul_le_mul_of_nonneg_right hb g.pos.le,g.pos])
  have hi := g.grid.first_le (hstart.trans q₀.arc.2)
  have hj := g.grid.first_le (hy.trans q₂.arc.2)
  have hk := g.grid.first_le (ht.trans q₁.arc.2)
  have hlen : y-r ≤ 3*N := by
    unfold r
    linarith only [ht,p.high,g.pos,mul_le_mul_of_nonneg_right hb g.pos.le]
  have h₁' : Cubic.jumps g.grid.logPoint (h.kineticTrace t X)
      (g.grid.firstFace r) (g.grid.firstFace y) ≤ σ := by
    refine le_trans ?_ h₁
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => norm_nonneg _)
    intro n hn'
    exact Finset.mem_Ico.mpr ⟨hi.trans (Finset.mem_Ico.mp hn').1,(Finset.mem_Ico.mp hn').2.trans_le hk⟩
  rw [← h.kineticTrace_row hw q₂]
  refine Cubic.Feed.end_estimate (Y:=h.kineticTrace t X) (F:=h.kineticForce t X)
    g.grid.logPoint_mono hK hn hs (by norm_num) q₀.arc q₂.arc hj hy ht hlen ?_ ?_ h₁'
  · rw [h.kineticTrace_row hw q₀]
    exact h₀
  intro n hn' z hz hu
  exact ⟨h.kineticTrace_deriv hw hm t X (hn'.2.trans q₂.bound) hz,
    (he n ⟨hn'.1,hn'.2.trans hk⟩ z hz ⟨hu.1,hu.2.trans ht⟩).1⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

