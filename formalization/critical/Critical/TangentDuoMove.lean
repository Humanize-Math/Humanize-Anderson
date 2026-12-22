import Critical.TangentDuoDepthRows
import Critical.TangentDuoTiming
import Critical.TangentDuoEnergy
import Critical.SpatialRestartMacroTerminal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoMoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1250000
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



variable {h : s.Room w} {D₀ : ℝ}


namespace FlatBoard

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room


variable {H t d ε : ℝ} {v : Input} {i : ℕ}


open Shot
local notation "η₀" => ((η₁)/8)
local notation "π₁" => coord ((last)+1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem smaller_eight {Z : Set (ℕ → Ω)} (hZ : MeasurableSet Z)
    {f : (ℕ → Ω) → ℂ} {a : ℝ} (hc : Capped ((ν₀).restrict Z) 128 f a) :
    Capped ((ν₀).restrict Z) 8 f a := by
  obtain ⟨Y,hY,hy⟩ := hc
  refine ⟨Y, ?_, hy⟩
  have hb := ((hY.indicator hZ).limit (by decide : 8 ≤ 128)).mono_measure
    (Measure.restrict_le_self (s:=Z))
  refine hb.major hY.measured ?_
  filter_upwards [ae_restrict_mem hZ] with z hz
  rw [Set.indicator_of_mem hz]

theorem roll_read (i k : ℕ) (X : Column) (v : Input) (r : s.Shot y)
    (hv : forward (r₀) x.2.1 X = v) (hH : 0 ≤ H) {P₀ : ℝ}
    (ha : A+P₀ ≤ Real.exp (ε*N^((η₁)/2))/2)
    (hd : let a := h₀.contact r.bound r.arc
          let F := normalPulse a
          ∀ p : Ends, Capped ((ν₀).restrict (h₀.safe (s.grid.firstFace y))) 128
            (fun z => ⟪a.G z (F p.1),b.terminalDelta i k X (s.grid.firstFace y) z (a.G z (F p.2))⟫_ℂ)
            (P₀*H/a.S^3)) :
    (b.observedDepth k X r ≤ A*H →
      b.observedDepth i X r ≤ Real.exp (ε*N^((η₁)/2))/2*H) ∧
    (b.observedDepth i X r ≤ Real.exp (ε*N^((η₁)/2))/2*H →
      b.observedDepth k X r ≤ Real.exp (ε*N^((η₁)/2))*H) := by
  let a := h₀.contact r.bound r.arc
  let F := normalPulse a
  let Z := h₀.safe (s.grid.firstFace y)
  let Y := fun j (p : Ends) (z : ℕ → Ω) =>
    Reading.report a.positive (b.earlierMark j X v (Shot.factor A (r₀) x.2.1 X) r z) p
  have hs := a.positive
  have hj (p : Ends) : Capped ((ν₀).restrict Z) 128 (fun z => Y k p z - Y i p z) (P₀*H) := by
    have hu := (hd p).weighted (g:=fun z => Y k p z - Y i p z) (pow_nonneg hs.le 3)
    refine (hu ?_).mono ?_
    swap
    · change a.S^3*(P₀*H/a.S^3) ≤ P₀*H
      rw [mul_div_cancel₀ _ (pow_ne_zero 3 hs.ne')]
    refine .of_forall fun z => ?_
    have he := b.terminal_report_delta i k X v r p z
    change Y k p z - Y i p z = -(((a.S^3:ℝ):ℂ)*
      ⟪a.G z (F p.1),b.terminalDelta i k X (s.grid.firstFace y) z (a.G z (F p.2))⟫_ℂ) at he
    change ‖Y k p z - Y i p z‖ ≤ a.S^3 * ‖⟪a.G z (F p.1),
      b.terminalDelta i k X (s.grid.firstFace y) z (a.G z (F p.2))⟫_ℂ‖
    rw [he,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hs.le 3)]
  have hp := s.pos
  have hb := mul_le_mul_of_nonneg_right ha hH
  constructor
  · intro hm
    apply (b.observedDepth_iff i X r hv (by positivity)).mpr
    intro p
    have h₁ := (b.observedDepth_iff k X r hv (Y:=A*H) (by positivity)).mp hm p
    refine ((h₁.sub (hj p) (by decide)).major ?_).mono (by linarith only [hb])
    refine .of_forall fun z => ?_
    change ‖Y i p z‖ ≤ ‖Y k p z - (Y k p z - Y i p z)‖
    rw [sub_sub_cancel]
  · intro hm
    apply (b.observedDepth_iff k X r hv (by positivity)).mpr
    intro p
    have h₁ := (b.observedDepth_iff i X r hv (Y:=Real.exp (ε*N^((η₁)/2))/2*H) (by positivity)).mp hm p
    refine (((hj p).add h₁ (by decide)).major ?_).mono
      (by linarith only [hb,mul_nonneg hp.le hH])
    refine .of_forall fun z => ?_
    change ‖Y k p z‖ ≤ ‖Y k p z - Y i p z + Y i p z‖
    rw [sub_add_cancel]

theorem roll_live (i k : ℕ) (X : Column) (v : Input)
    (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) (hH : 0 ≤ H)
    {P₀ : ℝ} (ha : Real.exp (β*A/256)+P₀ ≤ Real.exp (β*A/128))
    (hd : let a := h₀.contact hl.le ht
          let F := markedSource a
          Capped ((ν₀).restrict (h₀.safe l)) 128
            (fun z => ⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ)
            (P₀*H/a.S^3))
    (hi : Capped ((ν₀).restrict (h₀.safe l)) 8
      (h₀.terminalLive hl.le ht v ((b.terminalMotion i X).response l) (Shot.factor A (r₀) x.2.1 X) p)
      (Real.exp (β*A/256)*H/(radiusTime t)^3)) :
    Capped ((ν₀).restrict (h₀.safe l)) 8
      (h₀.terminalLive hl.le ht v ((b.terminalMotion k X).response l) (Shot.factor A (r₀) x.2.1 X) p)
      (Real.exp (β*A/128)*H/(radiusTime t)^3) := by
  let a := h₀.contact hl.le ht
  let F := markedSource a
  have hs : a.S = radiusTime t := by change (Real.exp (- -t))^2 = (Real.exp t)^2;rw [neg_neg]
  have hb := smaller_eight (h₀.safe_meas hl.le) hd
  refine ((hi.sub hb (by decide)).major ?_).mono ?_
  · refine .of_forall fun z => ?_
    let Y := fun j => h₀.terminalLive hl.le ht v ((b.terminalMotion j X).response l) (Shot.factor A (r₀) x.2.1 X) p z
    let V := ⟪a.G z (F p.1),b.terminalDelta i k X l z (a.G z (F p.2))⟫_ℂ
    have he : Y k - Y i = -V := b.terminal_live_delta i k X v hl.le ht p z
    change ‖Y k‖ ≤ ‖Y i - V‖
    rw [show Y k = Y i - V by rw [sub_eq_iff_eq_add.mp he]; abel]
  · change Real.exp (β*A/256)*H/(radiusTime t)^3 + P₀*H/a.S^3 ≤ _
    rw [hs, ← add_div, ← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hH)
      (pow_nonneg (a.positive.le.trans_eq hs) _)

end FlatBoard

namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "η₁" => (1/100000000 : ℝ)
local notation "η₀" => ((η₁)/8)
open Alarm.OffBall Alarm.Selection Shot Room
theorem SensorSetup.roll_price {u : ℝ} (g : SensorSetup W φ m B K u)
    (hsc : Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M))
    (hd : DecisionJets W φ m B) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ d : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ᶠ N in atTop,
    ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
    ∀ {s : Gauge W φ m B A} {x : State} {h : s.Room (-A,x,0)} {θ D₀ : ℝ}
      (b : FlatBoard h θ D₀), (-A,x,0) ∈ Plate β J A →
      x.2.1^2 * A ≤ 128 → Through (s.sample x) P (-β*A) (2*R) →
      1 ≤ θ*Real.log A → |D₀| ≤ A → ∀ {X : Column} {H : ℝ},
      0 ≤ H → ‖forward (Tangent.Radii.radius A A θ 0) x.2.1 X‖ ≤ Real.exp (7*A)*H →
      |Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X| ≤ H →
      ∀ {v : Input}, forward (Tangent.Radii.radius A A θ 0) x.2.1 X = v →
      b.RollPrice X v N H ε d := by
  obtain ⟨L,γ,hL,hγ,hn⟩ := Room.warm_legs q
  obtain ⟨T,κ,hT₀,hκ,hm⟩ := Room.live_shell q
  have hwidth : Gauge.sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have he := Room.terminal_energy W φ m hB family K g.spatial_plus hT hh hδ hβ hd hwidth g.localized
  filter_upwards [g.terminal_hits hsc hB family hnorm hT hh hδ hβ hg,ht.eventually he]
    with R hhit he
  filter_upwards [hhit,ht.eventually he] with J hhit he
  intro d ε hε
  let D := d+1+3
  let o := 4*D+19+(1+13)+1
  obtain ⟨A₀,h₀⟩ := eventually_atTop.1
    ((hhit D).and ((he (η:=η₀) (by norm_num) (by norm_num)).and
      ((Room.coord_small (W:=W) (B:=B) φ m).and
        ((annularGain_large 64).and (annularGain_large 128)))))
  filter_upwards [FlatBoard.roll_scales hε q.beta L o,FlatBoard.roll_scales hε q.beta T o,
    eventually_ge_atTop A₀,eventually_ge_atTop (4*φ.radius),
    eventually_ge_atTop (2*m.d.φ.radius),eventually_ge_atTop m.dependency,
    eventually_ge_atTop (24:ℝ),eventually_ge_atTop (2*Real.pi/β),
    (tendsto_id.const_mul_atTop hγ).eventually (eventually_ge_atTop (2*historyExponent m+60)),
    (tendsto_id.const_mul_atTop hκ).eventually (eventually_ge_atTop (2*historyExponent m+60))]
    with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  intro A hNA hAN s x h θ D₀ b hP hq hr hθ hD X H hH hv ht v hf
  obtain ⟨hp,he,hG,hg₁,hg₂⟩ := h₀ A (h₃.trans hNA)
  have hB' : Trajectory.Body.Safe β (2*J) A x := by
    have hu : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at hu
  have hφ := h₄.trans hNA
  have heps : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hprice : historyExponent m+23 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le]
  have hγ' := h₉.trans (mul_le_mul_of_nonneg_left hNA hγ.le)
  have hκ' := h₁₀.trans (mul_le_mul_of_nonneg_left hNA hκ.le)
  have hw : A ≤ -(-A,x,(0:State)).1 := (neg_neg A).ge
  have hg (t : ℝ) (hy : t < -β*A) : Alarm.Thermal.Slender t := by
    have hπ' := (div_le_iff₀ q.beta).mp (h₈.trans hNA)
    refine ⟨Real.exp_le_one_iff.mpr (by nlinarith only [hy,s.pos,q.beta]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hy,Real.add_one_le_exp (-t)]
  have hit {i k : ℕ} (hk : k ≤ b.grid.part.count)
      (hs : ∀ j ∈ Set.Ico i k, b.observedDepth j X (s.flat_shot b.grid j) ≤ A*H) :=
    hp b hP hq hr hθ hD hH hv ht (o:=1) (i:=i) hk (by simpa only [pow_one] using hs)
  constructor
  · intro i k hi hk hs y hy hm₀ r
    obtain ⟨E,hE,hE',hF⟩ := he h r.bound r.arc hy hB' hr
    refine b.roll_read i k X v r hf hH (h₁ hNA hAN).1 ?_
    intro a F p
    have hh : y ≤ b.grid.atTime i + ((d+1:ℕ):ℝ)*Real.log A := by simpa using hm₀
    exact b.terminal_power hd (normalPulse a) X hi r.bound r.arc hw hφ
      (h₅.trans hNA) (h₆.trans hNA) (h₇.trans hNA) hh (hG h heps _ _ r.bound) hg₁ hg₂ ht p
      hγ hL (hn h r.bound r.arc (hg y hy)) (hit hk hs p.2)
      hE hE' (Real.exp_pos (A^(η₀))).le (hF.mono fun _ hz hnot => (hz hnot p).2)
      hprice hγ'
  · intro i k hi hk hs t hy hm₀ l hl hu p a hleft
    obtain ⟨E,hE,hE',hF⟩ := he h hl.le hu hy hB' hr
    refine b.roll_live i k X v hl hu p hH (h₂ hNA hAN).2 ?_ hleft
    intro a' F
    have hh : t ≤ b.grid.atTime i + ((d+1:ℕ):ℝ)*Real.log A := by simpa using hm₀
    have hleg (z : ℕ → Ω) (u : UnitTorus) :
        FlatBoard.TerminalLeg a' z (markedSource a') u A T κ := by
      have hsq : Real.sqrt a'.S = Real.exp (-a'.s) := Real.sqrt_sq (Real.exp_pos _).le
      unfold FlatBoard.TerminalLeg
      dsimp only
      rw [hsq]
      exact hm h hl.le hu (hg t hy) z u
    exact b.terminal_power hd (markedSource a') X hi hl.le hu hw hφ
      (h₅.trans hNA) (h₆.trans hNA) (h₇.trans hNA) hh (hG h heps _ _ hl.le) hg₁ hg₂ ht p
      hκ hT₀ hleg (hit hk hs p.2)
      hE hE' (Real.exp_pos (A^(η₀))).le (hF.mono fun _ hz hnot => (hz hnot p).1)
      hprice hκ'

end Board
end Gauge
end Critical.Shield.Method.Vary
