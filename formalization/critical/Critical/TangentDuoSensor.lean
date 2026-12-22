import Critical.TangentDuoHistory
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoSensorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)



/-- The measured coarser compensating force is controlled in every
slab by the same budget, including the first partially filled slab. -/
theorem flat_frozen_opening (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) (θ M : ℝ) :
    ∀ᶠ A in atTop, ∀ {N C J : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A θ),
      l ∈ between s N θ j → s.grid.t (l+1) ≤ A^o*s.grid.t 0 →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
    Regime C N θ → ‖w.2.1.2.1‖ ≤ 1 →
    ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      Even.Capped (d.frozenPointLaw (j+1)) 256 (d.frozenScaled hj X l) (Real.exp (A/25600)*H/s.startTime) := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  obtain ⟨t,ht⟩ := prefix_polynomial (W:=W) (φ:=φ) q m
  let n := layers θ o + 1
  let p := 204800*n+256
  have hn : 0 < p := by unfold p; omega
  have hn' : 256 ≤ 2*p := by unfold p; omega
  let a₀ := o*r+5+((o+1)*5+4)
  let b₀ := o*t+1
  filter_upwards [Method.meshes hp q.setup,Room.width_moment (Nat.mul_pos (by decide : 0 < 2) hn) W φ m hB,
    packed_scale W φ m hB, eventually_ge_atTop (responseRate m), eventually_ge_atTop (2*φ.radius),
    eventually_ge_atTop m.d.φ.radius, eventually_ge_atTop (layers θ o:ℝ),
    eventually_ge_atTop |M|, eventually_ge_atTop Reading.report_bound.choose,
    eventually_ge_atTop (3*(4/β^2)), eventually_ge_atTop q.setup.potential,
    eventually_ge_atTop (2+Even.pairCost p*2), Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (4*basisCharge)), finite_budget a₀ (b₀+38+o) n hn
      (by unfold p; omega)]
      with A hm hw hpu hR hφ hψ hJ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  intro N C J s w d hP j l hj hl hV hs hc h hgu X H hf
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hh := hf.nonneg
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hX := hf.cost o
  have hA := s.pos
  have hY : 4*basisCharge * ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (24*A)*(A^((o+1)*5+4)*H) := by
    have hu := hf.velocity
    refine (mul_le_mul h₆ hu (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hA]))
      (le_mul_of_one_le_left hh (one_le_pow₀ (by linarith only [s.large]))) hh
      (Real.exp_pos _).le
  have hT := d.origin_depth hj hl hV
  have hf (i : ℕ) (hi : i ≤ j) := d.earlier_time h hj hl hV hi
  have he (i : ℕ) (hi : i ≤ j) : level s N θ i < s.grid.k := d.level_open (hi.trans hj.le)
  have he' := d.between_lt hj hl
  have hv := d.frozen_packed_walk hP hφ hψ hj ((Nat.cast_le.mpr hT).trans hJ) hc
    (fun u hu => hpu _ hP.1 hu _) hs hgu hp ((by decide : 128 ≤ 256).trans hn')
    (hw _ d.room hL) hX hY (fun i hi => hr (he i hi) (hf i hi).1)
    (fun i hi _ => (hf i hi).2) (fun i hi => ht (he i hi) (hf i hi).1 hR)
    le_rfl he'.le (ht he' hV hR)
  have hu := transfer_growth s (row_growth s h.ready.large d.fit.low h₁ h₂ h₃ h₄ o) h₅ b₀
  have hz := h₇ (Nat.succ_le_succ hT)
    (le_add_of_nonneg_right (transferPrice_nn s M N p o b₀)) hu
  obtain ⟨Y,hY',hY''⟩ := hv
  refine (Even.Capped.mono_measure (μ:=ν₀) (p:=256)
    (f:=d.frozenScaled hj X l) ⟨Y,hY'.limit hn',hY''⟩ Measure.restrict_le_self).mono ?_
  apply div_le_div_of_nonneg_right _ s.startTime_pos.le
  unfold a₀ at hz
  rw [pow_add _ (o*r+5)] at hz
  simpa only [mul_assoc,b₀] using mul_le_mul_of_nonneg_right hz hh

theorem flat_origin_sensor (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (o : ℕ) :
    ∀ᶠ A in atTop, ∀ {N θ M J c : ℝ} {s : Gauge W φ m B A} {w : Input}
    (d : Board s w N θ M), w ∈ Plate β J A →
    ∀ {j l : ℕ} (hj : j < Tangent.Radii.count N A θ),
      l ∈ between s N θ j → s.grid.t (l+1) ≤ A^o*s.grid.t 0 →
      d.FrozenActivation (j+1) (Real.exp (-(1/50)*A)) →
    ‖w.2.1.2.1‖ ≤ 1 →
    ∀ {X : TangentV} {H : ℝ}, d.FlatScale X H →
      Even.Capped (d.frozenPointLaw (j+1)) 256 (d.frozenScaled hj X l) (Real.exp (A/25600)*H/s.startTime) →
      d.FrozenPrice hj X l H c := by
  obtain ⟨b,K,hb,hp⟩ := hp
  obtain ⟨r,hr⟩ := grow_plate (W:=W) (φ:=φ) q m K
  filter_upwards [Method.meshes hp q.setup,Room.width_moment (by decide : 0 < 256) W φ m hB,
    eventually_ge_atTop (sensorCost q K),price_uniform_eventually (o+o*r+((o+1)*5+4)+7)]
    with A hm hw hK he
  intro N θ M J c s w d hP j l hj hl ht hact hgu X H hf hu
  have hp : RateProbes s K := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hh := hf.nonneg
  have hL : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hP.1
  have hX := hf.cost o
  rw [←short_scaling] at hX
  exact d.frozen_price_near hj (Finset.mem_Ico.mp hl).2 ht hp hgu hh hK
    (hr (d.between_lt hj hl) ht) hX
    (hw _ d.room hL) hu hact (he hh)


theorem flat_current (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    let L := (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q h K)) (by norm_num : (0:ℝ) ≤ 26))).choose
    ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    ∀ {χ : ℝ}, 0 < χ →
    ∀ a f n : ℕ, 1 ≤ f → ∀ᶠ N in atTop,
    ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), w ∈ Plate β J A →
      ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {X : TangentV} {H u : ℝ}, d.FlatScale X H →
      ∀ {j} (hj : j < Tangent.Radii.count N A θ),
        ∀ {E : Set (ℕ → Ω)}, d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.FrozenStages hj X (a+Even.offsetDegree χ A) f n u H E →
        ∀ l ∈ between s N θ j, d.FrozenPrice hj X l H (frozenExponent q h K) := by
  intro L m hm hw hloc hfam χ hχ a f n hf
  subst h
  have hc : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    have h₁ := allGain_nn m K
    have h₂ := q.setup.loss.pos
    have h₃ := historyExponent_nonneg m
    positivity
  have hs : FrozenPrepared W φ m B (max 0 (frozenExponent q m.H K) + 26) := by
    obtain ⟨C,_,hp'⟩ := (frozen_window W φ q.setup.pos B hb K
      (add_nonneg (le_max_left 0 (frozenExponent q m.H K)) (by norm_num : (0:ℝ) ≤ 26))).choose_spec
      rfl hw hloc hfam
    exact ⟨b,K,C,hb.le,hp'⟩
  rw [max_eq_right hc] at hs
  obtain ⟨b₀,K₀,C,hb₀,hc'⟩ := hs
  let c := frozenExponent q m.H K
  have hp := hfam.profiles
  have he := frozen_high_explicit W φ m B hb hloc (by decide : 0 < 128)
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((hc' (f+2+2*(4*n)) n).and
    (flat_origin_sensor W φ m hB hp (f+2+2*(4*n))))
  filter_upwards [he,flexible_pulse W φ m B hχ a n hf,
    eventually_ge_atTop L] with N h₁ h₂ h₄
  intro A θ M J s w d hP hgu X H u he' j hj E hs hst
  have hA := s.pos
  have hl : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [hA]).trans hP.1
  have hh : d.FrozenHigh X 256 H c := by
    exact h₁ d hl hgu X he'.velocity (fun hy => (balancing_norm s.pos.le hy).trans he'.velocity)
  obtain ⟨hw,ho⟩ := hL A (h₄.trans d.fit.low)
  intro l hmem
  rcases hst l hmem with ⟨ht,hu⟩|⟨ht,hu⟩
  · exact ho d hP hj hmem ht hs.activation hgu he' hu
  obtain ⟨ε,D,κ,o,hε,hz⟩ := hw s
  exact h₂ d hj hmem hh ht hε hb₀ le_rfl hz hs.measurable hs.tail hs.compact hs.cells hu


end Board
end Gauge
end Critical.Shield.Method.Vary
