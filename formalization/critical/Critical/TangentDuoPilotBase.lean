import Critical.TangentDuoPilotModes
import Critical.OriginSlopeColumn
import Critical.OriginNoiseRates
import Critical.TransitArcScalarRows
import Critical.TangentFlowPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPilotBudgetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance duoPilotBudgetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1100000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 

open scoped ComplexConjugate
open Room
namespace Shot

open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

open Outer.Residual.ThirdLocal
variable (p h)

theorem pilot_rough_root {A N θ g Q R : ℝ} (p₁ : Fit N A θ)
    (ht : 100000 ≤ root N) (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hc : Real.sqrt Q ≤ g*((Real.exp 1)^2 * root N ^ 2)) :
    let D := 8*Real.exp 1^2
    let C₁ := (1+2*D^2+R*D)/root N^47
    root N*(beamRate A*Q)/16 ≤ C₁ ∧ root N*(R*Real.sqrt Q)/16 ≤ C₁ ∧
      root N^(-200:ℤ) ≤ C₁ := by
  intro D C₁
  let T := root N
  have hn := zero_lt_one.trans p₁.positive
  have ha := hn.trans_le p₁.low
  have hu : 1 ≤ T := by linarith only [ht]
  have hv := zero_lt_one.trans_le hu
  have h₃ : (g*T^50)^2 = g^2*N := by
    unfold T
    rw [mul_pow,← pow_mul,show 50*2 = 100 by decide,hundred hn]
  have h₅ : g*T^50 ≤ 8 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
    rw [h₃];linarith only [hq]
  have h₆ : beamRate A ≤ T^26 := by
    rw [← Real.rpow_le_rpow_iff (by unfold beamRate; positivity : 0 ≤ beamRate A)
      (by positivity : 0 ≤ T^26) (by norm_num : (0:ℝ) < 4)]
    unfold T
    rw [beamRate,← Real.rpow_mul ha.le,show (1/4:ℝ)*4=1 by norm_num,Real.rpow_one,
      show (4:ℝ)=↑(4:ℕ) by norm_num,Real.rpow_natCast,← pow_mul,
      show 26*4=100+4 by decide,pow_add,hundred hn]
    exact p₁.high.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left
      (show 2 ≤ root N ^ 4 from
        le_trans (by linarith only [ht] : 2 ≤ root N) (le_self_pow₀ hu (by decide))) hn.le))
  have hL : Real.sqrt Q*T^48 ≤ D := by
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ T^48)).trans
      ((le_of_eq (show g*(Real.exp 1^2*T^2)*T^48 = g*T^50*Real.exp 1^2 by ring)).trans
        (mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)))
  have hM : Q*T^74 ≤ D^2 := by
    have h₀ := pow_le_pow_left₀ (by positivity) hL 2
    rw [mul_pow,Real.sq_sqrt hQ,← pow_mul] at h₀
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 74 ≤ 48*2)) hQ).trans h₀
  have hD : 0 ≤ D := by unfold D;positivity
  have hN : 0 ≤ R*D := mul_nonneg hR hD
  have hT : 0 < root N := hv
  refine ⟨?_,?_,?_⟩
  · have hc₀ := mul_le_mul_of_nonneg_right h₆ hQ
    have hc₁ := mul_le_mul_of_nonneg_left hc₀ hv.le
    apply (le_div_iff₀ (by positivity : 0 < root N^47)).mpr
    change T*(beamRate A*Q)/16*T^47 ≤ _
    have hk := mul_le_mul_of_nonneg_right hc₁ (by positivity : 0 ≤ T^47)
    linarith only [hk,hM,hN,sq_nonneg D]
  · apply (le_div_iff₀ (by positivity : 0 < root N^47)).mpr
    change T*(R*Real.sqrt Q)/16*T^47 ≤ _
    linarith only [mul_le_mul_of_nonneg_left hL hR,hN,sq_nonneg D]
  · change T^(-(↑(200:ℕ)):ℤ) ≤ (1+2*D^2+R*D)/T^47
    rw [zpow_neg,zpow_natCast,← one_div]
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hu (by decide : 47 ≤ 200))).trans
      (div_le_div_of_nonneg_right (by linarith only [sq_nonneg D,hN]) (by positivity))

open Tangent.Cubic
open Tangent.Cubic.Warm (leg_pos)
variable {p h}

/-- The two factors of the covariance are charged separately before summing the
two tangent positions. The four exterior heat weights are kept explicit. -/
theorem PilotRows.legs (b : p.PilotRows h t N C)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) {σ d l J : ℝ} (hs : 0 < σ)
    (hd : |t^2*d| ≤ J*σ) (hl : |l/w.2.1.2.1| ≤ 1600*σ)
    {u : MatrixData} (hu : ‖u‖ ≤ 1) (i j k l₁ : I) :
    let V := h.records t (readingVelocity t w.2.1.2.1 (d,l,σ • u)) k₀ y
    Cubic.Warm.leg (c₀).S i * Cubic.Warm.leg (c₀).S j * Cubic.Warm.leg (c₀).S k * Cubic.Warm.leg (c₀).S l₁ *
      ‖d2 ν₀ (V i j) (V k l₁)‖ ≤ 4*1043*(|J|+1601)*1024^2*C^2*σ := by
  intro V
  have hc := b.column hw hs hd hl hu
  let X := readingVelocity t w.2.1.2.1 (d,l,σ • u)
  have he : V = (p.channels h t).channels X := p.records_eq h t X
  rw [he]
  have hL := PilotPrice.d2_le (U := (p.channels h t).channels X i j)
    (V := (p.channels h t).channels X k l₁)
    (b.bill.plain i j) (b.bill.plain k l₁) (hc i j) (hc k l₁)
  have hp := (c₀).positive
  have hs₀ := pilot_cool hp i j
  have hs₁ := pilot_cool hp k l₁
  have hu₀ := zero_le_one.trans (pilot_one hp k l₁)
  have hcost := mul_le_mul hs₀ hs₁ (by unfold Cubic.Warm.leg;positivity) (by norm_num)
  have hC := b.bill.positive
  have hh : 0 ≤ J := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) hs
  rw [abs_of_nonneg hh]
  refine (mul_le_mul_of_nonneg_left hL (by unfold Cubic.Warm.leg;positivity)).trans ?_
  have hpay := mul_le_mul_of_nonneg_right hcost
    (by positivity : 0 ≤ 4*1043*(J+1601)*C^2*σ)
  linarith only [hpay]

end Shot
end Gauge
end Critical.Shield.Method.Vary

end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPilotBaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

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
variable {hu : β ≤ 1/100000000}

open Tangent Shot Outer.Residual Tangent.Cubic Tangent.Cubic.Warm Room
open TwoLoop.Physical Outer.Modulation
local notation "I" => PAM4D.Grid 4

/-- Uniform two-frequency centered estimates in the scheduled starting chart. -/
theorem pilot_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ N in atTop, ∀ {M θ R u : ℝ} {g : Gauge W φ m B M}
      {x : State} (p₁ : Fit N M θ),
      MeanPath.Interior (g.sample x) P R u → Trajectory.Body.Safe β J M x →
      ∀ fr : g.FreeLevel x,
      let t := Tangent.Radii.radius N M θ 0
      let p := g.scheduled p₁ hu (Nat.zero_le _)
      let h := fr.around.self_of_nhds
      1/2 ≤ x.2.1*Real.sqrt N ∧ p.PilotRows h t N (K/root N^47) := by
  let D := 8*Real.exp 1^2
  let R₁ := primaryRate φ (2*|J|) β
  let K := 1+2*D^2+R₁*D
  have hd : 0 ≤ D := by unfold D;positivity
  have hr : 0 ≤ R₁ := by unfold R₁ primaryRate; positivity
  have hK : 1 ≤ K := by unfold K;linarith only [sq_nonneg D,mul_nonneg hr hd]
  refine ⟨K,hK,?_⟩
  obtain ⟨M₀,h₀⟩ := eventually_atTop.mp
    ((alarm_windows q.beta B).and ((carrier_costs W φ m hprof B (2*|J|) (by positivity)).and
      (carrier_slopes W φ m hprof B (2*|J|) (by positivity))))
  filter_upwards [eventually_ge_atTop M₀,grows.eventually (eventually_ge_atTop (100000:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (Room.liftFactor q B)),
    pilot_three W φ m hprof B (J/2) hu,Room.guard_ready W φ m B (J/2) hu,
    short_exp (b:=1) zero_lt_one,eventually_ge_atTop B]
    with N hn hx' hx₀ hj hf hvel hg₀ hshort hB M θ R u g x p₁ hi hx fr t p h
  let a := h.contact p.bound p.arc
  have ht : 0 < t := p₁.pos (Nat.zero_le _)
  have heq : a.S = t^2 := by
    change Real.exp (-(-Real.log t))^2 = _
    rw [neg_neg,Real.exp_log ht]
  have hp := plate_at_base hx
  have he : h.data.g = x.2.1 := (values h.pos x h.inside).2.1
  obtain ⟨hg,hq,-⟩ := h.plate_strength hp p₁
  have hb : h.data.g^2*N ≤ 64 :=
    (mul_le_mul_of_nonneg_left p₁.low (sq_nonneg _)).trans ((le_div_iff₀ g.pos).mp hq)
  have hy : Real.log t ≤ -β*M := (first_early p₁).trans (by
    linarith only [mul_le_mul_of_nonneg_right hu g.pos.le,g.pos])
  obtain ⟨hw,h₁,h₂⟩ := h₀ M (hn.trans p₁.low)
  have ha := active_at_base hi hx h hw.1 hw.2 p.bound
  have hh : (law₀).real (h.safe (g.grid.firstFace (Real.log t)))ᶜ ≤ Real.exp (-100*M) := by
    refine (fr.rare p hy h).trans (Real.exp_le_exp.mpr ?_)
    have hc' : 100 ≤ crudePrice m + 2 := by
      linarith only [crudePrice_history m,historyExponent_nonneg m]
    linarith only [mul_le_mul_of_nonneg_right hc' g.pos.le]
  have hv := h.data.g_positive
  have hN := zero_lt_one.trans p₁.positive
  refine ⟨?_,?_⟩
  · rw [← he]
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hN.le]
    linarith only [hg,mul_le_mul_of_nonneg_right p₁.high (sq_nonneg h.data.g)]
  have hj₀ : 2*|J/2| ≤ root N := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hj,abs_nonneg J]
  obtain ⟨hl,hh',-⟩ := h.plate_physical hp p₁ (by linarith only [hx']) hx₀ hj₀ hf heq
  have hm : |h.data.c-1| ≤ 2*|J| * h.data.g^2/h.data.i.ε^2 := by
    have hu' : J/2 ≤ |J| := by linarith only [le_abs_self J,abs_nonneg J]
    rw [Room.data,(values h.pos x h.inside).1,(values h.pos x h.inside).2.1,record_scale]
    exact hp.2.2.bound.le.trans (by gcongr)
  have hk : g.grid.firstFace (Real.log t) < g.grid.k := Shot.initial_index p₁ hu g
  have hc := h₁ h hp.1 hg hq hk p.arc ha hm hl hh' p₁.positive.le p₁.high
  have hc' := h₂ h hp.1 hg hq hk p.arc ha hm hl hh' p₁.positive.le p₁.high
  have hi' := h.data.i.positive
  have hq₀ : Real.sqrt (Outer.amplitudeSq h.data.i a.S h.data.g) ≤
      h.data.g * (Real.exp 1 ^ 2 * root N ^ 2) := by
    have he₀ : Outer.amplitudeSq h.data.i a.S h.data.g = (h.data.g*(a.S/h.data.i.ε^2))^2 := by
      rw [Outer.amplitudeSq,mul_pow,div_pow,← pow_mul]
      ring
    rw [he₀,Real.sqrt_sq (by have := a.positive;positivity),heq]
    exact mul_le_mul_of_nonneg_left (h.shot_ratio hp p₁) hv.le
  obtain ⟨hQ,hV,hZ⟩ := Shot.pilot_rough_root p₁ hx' hv hb hr
    (show 0 ≤ Outer.amplitudeSq h.data.i a.S h.data.g by unfold Outer.amplitudeSq;positivity) hq₀
  obtain ⟨h₄,h₅,h₆⟩ := hvel fr.around p₁ hp ha hh
  have hg' := hg₀ h hp p₁
  have hcap : B/h.data.i.ε^2 ≤ Real.exp (4*M) := by
    rw [show h.data.i.ε = _ from record_scale h.pos x]
    change B / Real.exp (- - -M)^2 ≤ _
    rw [neg_neg]
    refine (div_le_iff₀ (by positivity)).mpr ?_
    have hb' : B ≤ Real.exp M := by linarith only [hB,p₁.low,Real.add_one_le_exp M]
    refine hb'.trans ?_
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith only [g.pos]
  refine ⟨⟨(zpow_nonneg (Real.rpow_nonneg hN.le _) _).trans hZ,hg'.high,
    fun i j => (PilotPrice.of_charged (hc i j).2.2.2.1).relax hV,
    fun i j => (PilotPrice.of_charged (hc i j).2.2.2.2).relax hV,
    fun i j => (PilotPrice.of_charged (hc i j).1).relax hQ,
    fun i j => (PilotPrice.of_charged (hc i j).2.1).relax hQ,
    fun i j => (PilotPrice.of_charged (hc i j).2.2.1).relax hQ,
    fun i j l k => (PilotPrice.of_charged (hc' i j l k)).relax hQ⟩,hg',heq,ht,hv.trans_eq he,
    hcap,hh,?_,hZ,h₄,h₅,h₆⟩
  exact le_trans (by simpa using (hshort p₁.low).le : Real.exp (-M) ≤ root N^(-200:ℤ)) hZ

/-- Four external frequencies retained at the actual starting face. -/
theorem Room.PathProbes.initial_d₂ (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {M θ R u : ℝ} {g : Gauge W φ m B M}
      {b : ℝ → State} {r σ l : ℝ} {L : Coordinates.Kinetic}
      (_p₁ : Fit N M θ),
      MeanPath.Interior (g.sample (b r)) P R u → Trajectory.Body.Safe β J M (b r) →
      ∀ fr : g.FreeLevel (b r), 0 < σ → ‖L‖ ≤ 1 →
      |σ⁻¹*l| ≤ 800/Real.sqrt N → cellMassSpeed M N J σ b r →
      let h := fr.around.self_of_nhds
      let t := Tangent.Radii.radius N M θ 0
      let Y := readingVelocity t (b r).2.1 (arcDirection b r l (σ • L))
      let V := h.records t Y (g.grid.firstFace (Real.log t)) (Real.log t)
      let s₀ := radiusTime (Real.log t)
      ∀ i j k l : I, Cubic.Warm.leg s₀ i * Cubic.Warm.leg s₀ j * Cubic.Warm.leg s₀ k * Cubic.Warm.leg s₀ l *
        ‖d2 law₀ (V i j) (V k l)‖ ≤ σ/root N^92 := by
  obtain ⟨K,-,hK⟩ := pilot_rows W φ m hprof B J hu
  let c := 4*1043*(|J|+1601)*1024^2*K^2
  filter_upwards [hK,grows.eventually (eventually_ge_atTop c),
    grows.eventually (eventually_ge_atTop (1:ℝ))] with N hn hc hN M θ R u g b r σ l L
    p₁ hi hx fr hs hL hl hm h t Y V s₀ i j k l₁
  obtain ⟨hg,hb⟩ := hn p₁ hi hx fr
  have ht := zero_lt_one.trans p₁.positive
  have hg₀ : 0 < (b r).2.1 := pos_of_mul_pos_left
    (by linarith only [hg] : 0 < (b r).2.1*Real.sqrt N) (Real.sqrt_nonneg _)
  have hl₀ : |l/(b r).2.1| ≤ 1600*σ := by
    rw [abs_div,abs_of_pos hg₀,div_le_iff₀ hg₀]
    refine (origin_slope hl hs).trans ((div_le_iff₀ (Real.sqrt_pos.mpr ht)).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hg hs.le]
  have h₀ := hb.legs fr.around hs (origin_mass p₁ hm hs) hl₀ hL i j k l₁
  have hs₀ : s₀ = t^2 := by
    change Real.exp (Real.log t)^2 = t^2
    rw [Real.exp_log (p₁.pos (Nat.zero_le _))]
  rw [hs₀]
  rw [hb.time] at h₀
  refine h₀.trans ?_
  have hq := zero_lt_one.trans_le hN
  have hc' : c ≤ root N^2 := hc.trans (le_self_pow₀ hN (by decide))
  calc
    _ = c*σ/root N^94 := by unfold c; field_simp; exact Or.inl (by ring)
    _ ≤ root N^2*σ/root N^94 := by gcongr
    _ = _ := by field_simp;ring

end Gauge
end Critical.Shield.Method.Vary

end

