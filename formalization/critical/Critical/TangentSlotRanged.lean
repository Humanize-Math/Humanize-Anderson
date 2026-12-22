import Critical.TangentSlotProximity
import Critical.TangentSlotNearWest
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateRangedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000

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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source

local notation "τ₀" => s.grid.logPoint (j+1)


open Shot

/-- Control both tagged ends of the differentiated resolvent by actual
heat sources.  The unbounded kinetic derivative is costed in the graph norm. -/
theorem scheduled_aperture (q : Plan β) (Ω : Type) [MeasurableSpace Ω] :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      Board.ReadySwitch s → 9*(256*(A^2/32769*Real.exp y)) ≤ 1 →
      SlotSize (h.contact hj hy) (A^2/32769*Real.exp y) (Real.exp A^21)
        (Real.exp (-(γ*A^2))) := by
  obtain ⟨κ,C,hκ,hC,h₀⟩ := slot_weight (ℕ → Ω) q.beta
  refine ⟨κ/672/32769,by positivity,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Reading.pulseCost),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.pulseCost/β)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Rings.ringGain),
    eventually_ge_atTop (7/(κ/672/32769)),eventually_ge_atTop (32769:ℝ)]
    with A ha hb hc hd hg hγ ha₀ P W φ B m s w h j hj y hy hr hlim
  let a := h.contact hj hy
  let b := Real.exp y
  let r := A^2/32769*b
  have ha₁ : 1 ≤ A^2/32769 := (one_le_div (by norm_num : (0:ℝ) < 32769)).mpr
    (ha₀.trans (le_self_pow₀ (by linarith only [ha₀]) (by decide)))
  have hxp : 1 ≤ Real.exp A := Real.one_le_exp_iff.mpr s.pos.le
  have hxp' : 12 ≤ Real.exp A^7 :=
    (show 12 ≤ Real.exp A by linarith only [hr.1,Real.add_one_le_exp A]).trans
      (le_self_pow₀ hxp (by decide))
  have hpos : 0 < b := Real.exp_pos _
  have hb' : a.S = b^2 := by change time (-y) = _;rw [time,neg_neg]
  have hl : a.S ≤ 1 := by
    refine hb'.trans_le (pow_le_one₀ hpos.le ?_)
    have hlim' : 9*(256*r) ≤ 1 := hlim
    have hh : b ≤ r := le_mul_of_one_le_left hpos.le ha₁
    linarith only [hlim',hh]
  have hh : b ≤ r := le_mul_of_one_le_left hpos.le ha₁
  have hr' : 0 < r := hpos.trans_le hh
  have hshort : 9*(256*r) ≤ 1 := hlim
  have hsmall : Spatial.Small b := ⟨hpos,by linarith only [hh,hshort],by
    linarith only [mul_le_mul_of_nonneg_right Real.pi_le_four hpos.le,hh,hshort]⟩
  have hs : a.S⁻¹ ≤ Real.exp A^6 := by
    change (time (-y))⁻¹ ≤ _
    rw [time,neg_neg]
    exact (hr.2.2 h hj hy).start
  have ht := hs.trans (pow_le_pow_right₀ hxp (by decide : 6 ≤ 7))
  have hV (z : ℕ → Ω) : ‖a.b.V z‖ ≤ Real.exp A^7 := by
    exact (hr.2.2 h hj hy).bare z
  have hp := pow_le_pow_right₀ hxp (by decide : 7 ≤ 21)
  refine ⟨hl,ht.trans hp,hr',hshort,one_le_pow₀ hxp,(Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)),?_,
    hg.trans (le_self_pow₀ hxp (by decide)),fun z => (hV z).trans hp,?_,?_⟩
  · have hin : a.S ≤ r^2 := hb'.trans_le (pow_le_pow_left₀ hpos.le hh 2)
    rw [← one_div]
    exact (one_div_le_one_div_of_le a.positive hin).trans (by rw [one_div]; exact ht.trans hp)
  · intro z
    exact (a.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right hl q.beta.le).trans
      (hd.trans (le_self_pow₀ hxp (by decide))))
  intro z x
  have hF : ‖Reading.pulse a x‖ ≤ Real.exp A^7 := by
    refine (Reading.pulse_budget a hl x).trans ?_
    rw [div_eq_mul_inv]
    exact (mul_le_mul hb hs (inv_nonneg.mpr a.positive.le) (Real.exp_pos _).le).trans_eq (by ring)
  have hG := (Reading.response_budget a z hl x).trans (hc.trans (le_self_pow₀ hxp
    (by decide : (7:ℕ) ≠ 0)))
  have hR : Decay.Prepared (a.b.V z) b heatCost :=
    h.prior_prepared hj hy hpos hb' z
  have hw := (h₀ hsmall h.cube a z rfl hb' hR x).trans (ha.trans (le_self_pow₀ hxp
    (by decide : (7:ℕ) ≠ 0)))
  rw [show Real.exp A^21 = (Real.exp A^7)^3 by ring,show A^2/32769*Real.exp y =
    14*(r/14) by unfold r b; ring]
  refine slot_side a hsmall hκ (show 0 < r/14 by positivity) (by linarith only [hshort])
    hxp' (hV z) ht hF hG hw ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hl' : 7 ≤ A*(κ/672/32769) := (div_le_iff₀ (by positivity)).mp hγ
  rw [show κ/b*(r/14/24) = κ*A^2/32769/336 by unfold r; field_simp; ring]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hl' s.pos.le]

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateDistantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance plateDistantSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateDistantBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^2/32769*(rad k)


omit [Nonempty Ω] [StandardBorelSpace Ω] in
private theorem aperture_cost {γ : ℝ} (hg : 0 < γ) (c u : ℝ) :
    ∀ᶠ A in atTop,
      4096*(Real.exp A^21)^11*Real.sqrt (Real.exp (-(γ*A^2)))*Real.exp ((c+3)*A) ≤
        Real.exp (-u*A) := by
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop (2*(c+u+300)/γ)] with A ha h
  have hp : 4096 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hA : 0 ≤ A := by linarith only [ha]
  have ht : 2*(c+u+300)*A ≤ γ*A^2 := by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hg).mp h) hA]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (Real.exp A^21)^11))
    (Real.sqrt_nonneg _)) (Real.exp_pos _).le).trans ?_
  rw [←pow_mul,←Real.exp_nat_mul,←Real.exp_add,
    Real.sqrt_eq_rpow,←Real.exp_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith only [ht,hA]

theorem aperture_distant (g : Regime C N θ) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (p : PT)
    (hfar : A^2*rad k < dist p.1 p.2)
    (hA : 32769 ≤ A) (hc : 0 ≤ c)
    (h₁ : d.FrozenHigh X 256 (σ₀) c)
    {E L : ℝ} (hh : SlotSize (d.site hk) (size₀) L E) {q₁ : ℝ}
    (h₂ : 4096*L^11*Real.sqrt E*Real.exp ((c+3)*A) ≤ q₁) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z q₁ ∧
      ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (ℓ₀) →
        ‖Reading.report (d.site hk).positive (d.current hk hk X z) p‖ ≤ (σ₀)*‖Z z‖ := by
  let R := 4096*L^11*Real.sqrt E
  obtain ⟨hi,_,hsize⟩ := d.scheduled_radius g hk
  obtain ⟨V,hV,hv⟩ := d.paused_amplitude hk hi (by linarith only [hA]) hc h₁
  have hR : 0 ≤ R := by have := hh.large; unfold R; positivity
  have hb := ((hV.norm).limit (by decide : 128 ≤ 256)).scale R
  rw [Real.norm_of_nonneg hR] at hb
  refine ⟨_,hb.mono h₂,?_⟩
  have hs₀ : (rad k) ≤ (size₀) := le_mul_of_one_le_left (d.fit.pos hk).le
    ((one_le_div (by norm_num : (0:ℝ)<32769)).mpr
      (hA.trans (le_self_pow₀ (by linarith only [hA]) (by decide))))
  have hdist : 32769*(size₀) < dist p.1 p.2 := by
    rw [show 32769*(size₀) = A^2*rad k by ring];exact hfar
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  filter_upwards [d.sample_reach hs hk X hi,d.sample_represent (X:=X) hs hk p,hv] with z hT hX hZ hz
  change ‖d.sampleEntry hk X p z‖ ≤ (σ₀)*‖R*‖V z‖‖
  rw [hX hz,norm_mul,Complex.norm_real,norm_neg,
    Real.norm_of_nonneg (show 0 ≤ (σ₀) from hσ.le),
    Real.norm_of_nonneg (mul_nonneg hR (norm_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((hh.report_west (v₀).2.1 (d.frozenState hk X z (ℓ₀))
    zero_lt_one hdist ?_).trans (mul_le_mul_of_nonneg_left hZ hR)) hσ.le
  intro u v hu hv
  rw [←inner_conj_symm]
  have he : (size₀)+(t₀)+(size₀) < dist p.2 p.1 := by
    rw [dist_comm];linarith only [hsize,hs₀,hdist,hh.pos]
  rw [hT hz hv hu he,map_zero]

/-- At fixed cutoff and macroscopic time, the marked heat reading has
arbitrary exponential decay outside the enlarged observation square. -/
theorem scheduled_distant (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) (c : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → A/2 ≤ -w.1 → ‖w.2.1.2.1‖ ≤ 1 → Regime C N θ →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ) (X : TangentV) (p : PT),
      A^2*Tangent.Radii.radius N A θ k < dist p.1 p.2 →
        ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp (-c*A)) ∧ ∀ᵐ z ∂ν₀,
          z ∈ d.room.self_of_nhds.safe (level s N θ k) →
          ‖Reading.report (d.site hk).positive (d.current hk hk X z) p‖ ≤
            scaling w A (Tangent.Radii.radius N A θ 0) X * ‖Z z‖ := by
  obtain ⟨γ,hγ,hy⟩ := Room.scheduled_aperture q Ω
  have hc := slot_exponent m K
  have ht := aperture_cost hγ (frozenExponent q m.H K) c
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ) (1/100) (by norm_num)
  obtain ⟨D₁,h₀'⟩ := eventually_atTop.1
    (((hy.and ht).and (switch_ready W φ m B)).and (hlim.eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/(9*256)))))
  filter_upwards [paused_high W φ m B zero_lt_one hL,
    eventually_ge_atTop D₁,eventually_ge_atTop (32769:ℝ)]
    with N h₁ h₃ h₄ A θ M C w s d hs hw hv g k hk X p hfar
  obtain ⟨⟨⟨hg,hh⟩,hd'⟩,hl⟩ := h₀' A (h₃.trans d.fit.low)
  refine d.aperture_distant (X:=X) g hs hk p hfar (h₄.trans d.fit.low)
    (by linarith only [hc] : 0 ≤ frozenExponent q m.H K) (h₁ d hw hv X) ?_ hh
  let r := s.scheduled d.fit d.small hk
  have hu : 9*(256*(A^2/32769*Real.exp (Real.log (Tangent.Radii.radius N A θ k)))) ≤ 1 := by
    rw [Real.rpow_natCast] at hl
    have hz := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show Real.log (Tangent.Radii.radius N A θ k) ≤ -(1/100)*A by
        linarith only [d.radius_upper hk])) (by positivity : 0 ≤ A^2)
    linarith only [hz,hl]
  have hi := hg d.room.self_of_nhds r.bound r.arc (hd' s) hu
  rw [Real.exp_log (d.fit.pos hk)] at hi
  exact hi

end Board
end Gauge
end Critical.Shield.Method.Vary
