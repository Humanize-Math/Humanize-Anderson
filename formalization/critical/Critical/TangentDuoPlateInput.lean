import Critical.TangentDuoPlateTight

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateInputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard

variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "last" => s.grid.firstFace (-β*A)

local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance plateInputSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateInputBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*n)


open PlatePulse
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "end₁" => (level) (j+1)
local notation "S₁" => h.safe (end₁)
local notation "k₀" => b.panelIndex j i
local notation "rk" => s.flat_shot b.grid k
local notation "time₁" => b.grid.atTime k
local notation "tube" => A^2*(rad k)


local notation "pay" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "vr" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "sold" => b.earlierMark k X (vr) (pay) (rk)



theorem plate_slender (hβ : 0 < β) (hA : 0 < A) (hπ : 2*Real.pi/β ≤ A) (hy : y ≤ -β*A) :
    Alarm.Thermal.Slender y := by
  have hε := (div_le_iff₀ hβ).mp hπ
  have hε' := Real.add_one_le_exp (-y)
  refine ⟨Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hA.le)), ?_⟩
  rw [← le_div_iff₀ (Real.exp_pos y),one_div,← Real.exp_neg]
  linarith only [hy,hε,hε']

/-- The selected aperture can be charged to the last macroscopic reading
before it. No denominator of a later reading is needed. -/
theorem plate_readings (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hc : 20 ≤ c) (n o : ℕ)
    (hwin : FrozenPrepared W φ m B (c+42)) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {D₀ : ℝ} (b : FlatBoard h θ D₀),
      A ≤ -w.1 → CommonDecision h → ∀ {H : ℝ} {X : Column} {j l : ℕ},
      j < b.grid.part.count → l ∈ b.faces j →
      let v := forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X
      a ≤ H → ‖v‖ ≤ Real.exp (8*A)*a →
      (∀ k ≤ j, b.observedDepth k X (s.flat_shot b.grid k) ≤ H) →
      (∀ k, b.EarlierSize k X v a (Real.exp A*a) (2*historyExponent m+60)) →
      (∀ k, b.PanelWide k X v a (Real.exp A*a) c) →
      (ν₀).real (h.safe (s.grid.firstFace (b.grid.atTime (j+1))))ᶜ
        ≤ Real.exp (-256*((c+64)*A)) →
      ∀ k ≤ j, ∀ i, b.Distant k l o i → b.Sampled j k l i n o X v a H c := by
  obtain ⟨U,K,C,hu,hprice⟩ := hwin
  obtain ⟨g⟩ := leg_rule q
  obtain ⟨L,γ,hL,hγ,hn⟩ := Room.warm_legs q
  obtain ⟨U₀,hread⟩ := recorded_read q
  filter_upwards [hprice o n,plate_view W φ m B hd hβ hθ hθ' c,
    density_ticket (P:=P) (W:=W) (β:=β) c o n g.hκ,
    (tendsto_id.const_mul_atTop g.hγ).eventually (eventually_ge_atTop (c+42)),
    (tendsto_id.const_mul_atTop hγ).eventually (eventually_ge_atTop (c+42)),
    eventually_ge_atTop (pressure m g L),
    eventually_ge_atTop U₀,eventually_ge_atTop (16:ℝ),eventually_ge_atTop (q.setup.loss.K+1),
    eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*Real.pi/β),account W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2)),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) β q.beta).eventually
      (ge_mem_nhds zero_lt_one),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) 1 zero_lt_one).eventually
      (ge_mem_nhds zero_lt_one)] with A hprice hview hticket h₁ h₂ h₃ h₀ hA hK hB hπ hacc h₄ ht ht'
  intro s w h D₀ b hw hc₀ H X j l _hj hl v a hH hv hobs hY hZ hsafe k hk i hi
  have ha := s.pos
  have ha₁ : 1 ≤ A := by linarith only [hA]
  have hB' := hB.trans (le_self_pow₀ ha₁ (by decide : (2:ℕ) ≠ 0))
  rw [Real.rpow_natCast] at ht
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at ht'
  have htube : A^2*b.grid.scale k ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (b.grid.interval k).2) (sq_nonneg _)).trans ht
  obtain ⟨ε,D,κ,n₀,he,hp⟩ := hprice s
  have ha' : 0 < a := Shot.factor_pos _ _ _ _
  have hH₀ := ha'.le.trans hH
  have hslender {y : ℝ} (hy : y ≤ -β*A) := plate_slender q.beta ha hπ hy
  have hsl := hslender (b.grid.interval k).2
  obtain ⟨hleft,hright⟩ := Finset.mem_Ico.mp hl
  have hi₀ := hi.2.1.trans_le ((b.terminal_levels hk).trans hleft)
  have hl' : l < s.grid.k := hright.trans_le (s.flat_shot b.grid (j+1)).bound
  have hi' : i+1 < s.grid.k := (show i+1 ≤ l from hi₀).trans_lt hl'
  have ht₀ := plate_inverse (s:=s) hi' hB' ht'
  have hr : 0 < sensorRadius s l := by
    unfold sensorRadius
    have := s.grid.pos (l+1)
    positivity
  have hr₀ : sensorRadius s l/4 ≤ 1 := by
    refine (div_le_one (by norm_num : (0:ℝ) < 4)).mpr (le_trans ?_ (by norm_num : (1:ℝ) ≤ 4))
    unfold sensorRadius
    exact (div_le_one (by positivity)).mpr (le_trans
      (Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hl').trans_eq (one_pow _).symm⟩)
      (one_le_pow₀ ha₁))
  refine b.plate_sample hd hc₀ hl hk hi hi' hsl htube he hu hp ha' hL hγ g
    h₁ h₂ h₃ (hn h (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc hsl) ht₀ hsafe hr hr₀ hA h₄ ?_ (hacc s) hc hv (hZ _) ?_ ?_
  · have hq : (s.grid.k:ℝ) ≤ q.setup.loss.K*A := s.grid.count
    refine le_trans (b:=A^2) ?_ (ht'.trans (Real.exp_le_exp.mpr (by linarith only [ha])))
    linarith only [ha₁,hq,mul_le_mul_of_nonneg_right hK ha.le]
  · have hh := b.recorded_level hl hi₀ hi.1
    have hh₁ := (b.panel_index_base j i).1
    have hobs' := (hobs _ hh₁).trans (le_mul_of_one_le_left hH₀ ha₁)
    have hobs'' := (b.observedDepth_iff _ X (s.flat_shot b.grid _) (rfl : forward
      (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X = v) (mul_nonneg ha.le hH₀)).mp hobs'
    have hstarted := hread b (d₀:=2) h₀ hH₀ le_rfl (fun {_} => hslender) hi' hh hobs''
    refine hview b hw hl hi₀ hi' le_rfl hi.2.2.1 ha' (hY _) (hZ _) ?_
    intro z
    exact (hstarted z).mono_measure (Measure.restrict_mono (Shot.later_safe _ (by
      rw [s.first_full hi']
      exact (hi₀.trans hright).le)) le_rfl)
  · exact fun p => hticket p

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
