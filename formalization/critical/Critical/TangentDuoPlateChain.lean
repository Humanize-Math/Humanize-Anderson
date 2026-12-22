import Critical.TangentDuoPlateInput
import Critical.TangentDuoPlateBand

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateChainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance plateChainSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateChainBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem plate_time (hA : 100 ≤ Real.log A) (k : ℕ) :
    1/(h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc).S ≤ Real.exp (3*A) := by
  have hf : -A ≤ b.grid.atTime 0 := by
    rw [b.grid.first]
    have hl := (b.grid.fit.brackets (Nat.zero_le _)).1
    rw [b.grid.fit.time_zero] at hl
    have hh : 2 ≤ Real.exp (Real.log A/100) := by
      linarith only [Real.add_one_le_exp (Real.log A/100),hA]
    rw [firstTime,Real.le_log_iff_exp_le (b.grid.fit.pos (Nat.zero_le _))]
    apply le_trans _ hl
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),Real.exp_add]
    exact mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le
  have he := hf.trans (b.grid.ordered (Nat.zero_le k))
  change 1/Real.exp (- -b.grid.atTime k)^2 ≤ _
  rw [neg_neg,sq,←Real.exp_add,one_div,←Real.exp_neg,Real.exp_le_exp]
  linarith only [he,s.pos]

private theorem plate_forward (A a g : ℝ) (X : Column) :
    ‖forward a g X‖ ≤ Real.exp (8*A)*Shot.factor A a g X := by
  unfold Shot.factor
  split
  · rename_i h
    rw [h,norm_zero]
    positivity
  rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
  exact le_max_right _ _

/-- Bootstrap for marked coordinates with support wider than a sensor.
Only the values at preceding grid points are used. -/
theorem plate_chain {u : ℝ} (g : SensorSetup W φ m B K u)
    (hd : DecisionJets W φ m B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hh : 103 < m.H)
    (hβ : β ≤ 1/100000000) (hθ : 0 < θ) (hθ' : θ ≤ 1/5000000000)
    (hχ : 0 < χ) (hn : 0 < n) (ho : 80+2+2*(4*n)+46 ≤ o) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
    {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
    |D₀| ≤ A → CommonDecision h → ‖x.2.1‖ ≤ 1 →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(restartPrice m K + 2)*A)) →
    ∀ {E : Set (ℕ → Ω)} {χ₁ : ℝ}, PanelSurvey h o n u χ₁ (frozenExponent q m.H K+60) E →
    (∀ k < b.grid.part.count,
      h.TerminalEnergy (h.contact (s.flat_shot b.grid k).bound (s.flat_shot b.grid k).arc)
        (s.grid.firstFace (b.grid.atTime k)) (1/2) (frozenExponent q m.H K)) →
    ∀ {H : ℝ} {X : Column},
    let v := forward (Tangent.Radii.radius A A θ 0) x.2.1 X
    let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
    ‖v‖ ≤ Real.exp (7*A)*H → a ≤ H →
    ∀ j < b.grid.part.count,
      (∀ k ≤ j, b.observedDepth k X (s.flat_shot b.grid k) ≤ H) →
      (∀ i ≤ j, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
      ∀ l ∈ b.faces j, A^o*s.grid.t 0 < s.grid.t (l+1) → b.LargeSlots j l X H χ u := by
  let c := frozenExponent q m.H K - 16
  have hc : 45 ≤ c := by
    unfold c
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  have hu : c+234 ≤ u := by
    unfold c
    linarith only [g.large']
  obtain ⟨L,γ,hL,hγ,hleg⟩ := Room.warm_legs q
  filter_upwards [plate_prices o n (layers θ (46+o)) hχ,
    plate_readings W φ m B hd hβ hθ (hθ'.trans (by norm_num)) (by linarith only [hc] : 20 ≤ c)
      n o (g.plate_window family),
    panel_tight W φ m B g.localized,
    terminal_size W φ m B hnorm (by linarith only [hh]),
    eventual_price (cutRadius o+1) 60,account W φ m B,
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop (512:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/θ)),
    (tendsto_id.const_mul_atTop hγ).eventually (eventually_ge_atTop (c+51)),
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(12:ℕ):ℝ) 1 zero_lt_one).eventually
      (ge_mem_nhds zero_lt_one),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (3*L^2)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Reading.report_bound.choose),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose*(4/β^2))),
    eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (28:ℝ),eventually_ge_atTop (q.setup.loss.K+1),
    eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (2*m.d.φ.radius),
    eventually_ge_atTop m.dependency,eventually_ge_atTop (2*Real.pi/β)]
    with A hprice hsamp hwide hsize hgate hacc hθ₁ hlog hlog' hγ' h₁ hL' h₂ h₃ h₄ hB hA hK hφ hm hdep hπ
  intro s x h D₀ b hD hd' h₀ hs hsafe E χ₁ hsurvey henergy H X v a hv hH j hj hobs hp l hl hafter
  have ha := s.pos
  have ha₁ : 1 ≤ A := by linarith only [hA]
  have ha' : 0 < a := Shot.factor_pos _ _ _ _
  have hH₀ := ha'.le.trans hH
  have hF : |a| ≤ H := by rwa [abs_of_pos ha']
  have hv₀ : ‖v‖ ≤ Real.exp (8*A)*a := plate_forward A _ _ X
  have hw : A ≤ -(-A,x,(0:State)).1 := (neg_neg A).ge
  have hv' : ‖v‖ ≤ Real.exp (7*A)*(Real.exp A*a) := by
    rw [←mul_assoc,←Real.exp_add,show 7*A+A=8*A by ring]
    exact hv₀
  have hF' : |a| ≤ Real.exp A*a := by
    rw [abs_of_pos ha']
    exact le_mul_of_one_le_left ha'.le (Real.one_le_exp_iff.mpr ha.le)
  have hbig := hwide b (mul_pos (Real.exp_pos _) ha').le h₀ (X:=X) hv' hF'
  have hhigh := hsize b (mul_pos (Real.exp_pos _) ha').le h₀ (X:=X) hv' hF'
  have hlow := hsize b hH₀ h₀ (X:=X) hv hF
  have hlast (k : ℕ) (hk : k ≤ b.grid.part.count) :
      s.grid.firstFace (b.grid.atTime k) ≤ s.grid.firstFace (-β*A) := by
    have hh := b.terminal_levels hk
    change _ ≤ s.grid.firstFace (b.grid.atTime b.grid.part.count) at hh
    rwa [b.grid.last] at hh
  have hs₁ := hsafe _ (hlast _ hj)
  have hs₂ : -(restartPrice m K + 2)*A ≤ -256*((c+65)*A) := by
    change -(1024*(frozenExponent q m.H K+64)+2)*A ≤ _
    unfold c
    linarith only [mul_nonneg (frozenExponent_nonneg m K) ha.le,ha]
  have hs' := hs₁.trans (Real.exp_le_exp.mpr hs₂)
  rw [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,div_le_one (Real.exp_pos _)] at h₁
  have hB' := hB.trans (le_self_pow₀ ha₁ (by decide : (2:ℕ) ≠ 0))
  have hr : 1 ≤ θ*Real.log A := by rw [mul_comm];exact (div_le_iff₀ hθ).mp hlog'
  have hcount : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A) := by
    have hq : (s.grid.k:ℝ) ≤ q.setup.loss.K*A := s.grid.count
    refine le_trans (b:=A^12) ?_ (h₁.trans (Real.exp_le_exp.mpr (by linarith only [ha])))
    refine le_trans (b:=A^2) ?_ (pow_le_pow_right₀ ha₁ (by decide))
    linarith only [ha₁,hq,mul_le_mul_of_nonneg_right hK ha.le]
  have ht := fun k => (hbig k).1
  have hu₁ := fun k (_ : k ≤ j) => (hbig k).2 _ (s.flat_shot b.grid k).bound
  have hread (i : ℕ) (hi : i ≤ j) (t : UnitTorus) :=
    b.terminal_reading_bound (o:=0) (hlow i) (by simpa only [pow_zero,one_mul] using hobs i hi)
      hH₀ hD (hacc s) h₄ (hs _ (hlast _ (hi.trans hj.le))) t
  refine b.plate_stage hd hj hl hafter hA hD hβ hw hθ' hθ₁ (by linarith only [hlog])
    hn ho hB' hφ hm hdep hH hc hu hprice hgate hr (fun i hi => hp _ (Nat.le_of_lt_succ hi))
    hread ht hobs hv₀ h₂ hcount (hacc s) h₁ h₃ h₄ (fun k _ => b.plate_time hlog k)
    hγ hL hγ' hL' (fun k _ => hleg h (s.flat_shot b.grid k).bound
      (s.flat_shot b.grid k).arc (plate_slender q.beta ha hπ (b.grid.interval _).2))
    hu₁ hs' hsurvey.measurable ?_ ?_ ?_ ?_
  · refine hsurvey.tail.trans (Real.exp_le_exp.mpr ?_)
    unfold c
    linarith only [ha]
  · exact fun z hz i hi => hsurvey.compact z hz i (hi.trans (hlast _ hj))
  · intro k hk
    obtain ⟨F,hF,hfee,hsource⟩ := henergy k (hk.trans_lt hj)
    refine ⟨F,hF,hfee.trans (Real.exp_le_exp.mpr ?_),hsource.mono fun z hx hz p => (hx hz p).2⟩
    unfold c
    linarith only [ha]
  · exact hsamp b hw hd' hj hl hH hv₀ hobs hhigh ht (hs'.trans
      (Real.exp_le_exp.mpr (by linarith only [ha])))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
