import Critical.TangentDuoSpinLaw
import Critical.TangentDuoSpinColumns

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinWholeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 950000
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


open Cubic.Warm Even
open Alarm.OffBall Alarm.Selection

namespace FlatBoard

def SpinTrack (b : FlatBoard h θ D₀) (i : ℕ) (g : ℝ) : Prop :=
  ∃ (κ Y : ℝ) (hk : 0 < κ),
    FreeSum.decayPrice (div_pos hk (by norm_num : (0:ℝ) < 128)) ≤ A ∧
    24 ≤ κ*D₀ ∧ 0 ≤ Y ∧ Y ≤ A/16 ∧ Y ≤ FreeSum.allowance A θ ∧
    FreeSum.decayVolume hk * Y ≤ FreeSum.localCap A θ/16 ∧
    FreeSum.cellPrice A D₀ * Y ≤ FreeSum.localCap A θ/16 ∧
    b.SpinUniform i g κ Y (Real.exp (-256*((historyExponent m+63)*A)))

theorem SpinTrack.patterns {b : FlatBoard h θ D₀} {i : ℕ} {g : ℝ}
    (ht : b.SpinTrack i g) : b.SpinPatterns i g := by
  intro hi hl hu
  letI := b.turn_pos hi
  obtain ⟨κ,Y,hk,hdec,hw,hY,h₁,h₂,_,_,hp⟩ := ht
  filter_upwards with t
  obtain ⟨S,hS,hμ,hz⟩ := hp hi hl hu t
  refine ⟨κ,Y,hk,hdec,hw,hY,h₁,h₂,S,hS,hμ.trans ?_,hz⟩
  exact Real.exp_le_exp.mpr (by linarith only [s.pos])

end FlatBoard

namespace Board
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0

open Cubic.Feed (duoScale)
open Tangent.Match
open FlatBoard Room
local notation "PT" => UnitTorus × UnitTorus


open FreeSum

private theorem spin_cover_price (m : Method q.setup) (K : ℝ) (hA : 1 ≤ A) :
    Real.exp (-256*(2*(frozenExponent q m.H K*A))) +
      Real.exp (-(restartPrice m K + 2)*A) ≤ Real.exp (-256*((historyExponent m+63)*A)) := by
  let c := frozenExponent q m.H K
  let v := Real.exp (-256*((historyExponent m+64)*A))
  have hk : historyExponent m + 64 ≤ 2*c := by
    unfold c
    linarith only [frozenExponent_history m K,historyExponent_nonneg m]
  have h₁ : Real.exp (-256*(2*(c*A))) ≤ v :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hk (zero_le_one.trans hA)])
  have h₂ : Real.exp (-(restartPrice m K + 2)*A) ≤ v := by
    apply Real.exp_le_exp.mpr
    have hu : 256*(historyExponent m+64) ≤ restartPrice m K+2 := by
      unfold restartPrice
      linarith only [frozenExponent_history m K,historyExponent_nonneg m]
    linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans hA)]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  have he : 2 ≤ Real.exp (256*A) :=
    le_trans (by linarith only [hA]) (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  exact le_of_eq (by ring)

private theorem spin_caps {V : ℝ} (h : 1 ≤ A) (ht : 0 < θ) (ht' : θ ≤ 1) (hv : 0 ≤ V)
    (hu : cellPrice A D₀ * V ≤ localCap A θ/16) :
    V ≤ A/16 ∧ V ≤ allowance A θ := by
  have hw : V ≤ localCap A θ/16 :=
    (le_mul_of_one_le_left hv (one_le_pow₀ (by linarith only [abs_nonneg (D₀*Real.log A)] : (1:ℝ) ≤ 2*(|D₀*Real.log A|+1)))).trans hu
  have hh : localCap A θ ≤ A := Real.rpow_le_self_of_one_le h (by linarith only [ht'])
  refine ⟨hw.trans (div_le_div_of_nonneg_right hh (by norm_num)),?_⟩
  have hi : localCap A θ ≤ allowance A θ :=
    Real.rpow_le_rpow_of_exponent_le h (by linarith only [ht])
  linarith only [hw,hi,hv]

theorem spin_track_ready
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hd : DecisionJets W φ m B) (hpat : Room.TerminalPatterns W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      (-A,x,0) ∈ Plate β J A → 0<x.2.1 → Through (s.sample x) P (-β*A) (2*R) →
      ∀ i < p.grid.part.count, p.SpinTrack i x.2.1 := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  unfold Room.TerminalPatterns at hpat
  dsimp only at hpat
  filter_upwards [ht.eventually hpat,
    ht.eventually (terminal_safe (restartPrice_nonneg m K) family hh hB hδ hβ hT hcover.1 hcover.2)]
    with R hp hs
  filter_upwards [ht.eventually hp,ht.eventually hs] with J hp hs
  intro θ hθ hθ'
  obtain ⟨C,κ,hC,hκ,_,hp⟩ := hp hθ hθ'
  have hk : 0 < κ/16 := by positivity
  filter_upwards [eventually_ge_atTop (24/(κ/16))] with D₀ hD
  have hD₀ : 24 ≤ κ/16*D₀ := (div_le_iff₀' hk).mp hD
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (hp.and (hs.and
    ((gradient_budget q.setup φ (show 0 < κ/8 by positivity) hθ C D₀).and
      (gradient_budget q.setup φ hk hθ C D₀))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1/β),
     eventually_ge_atTop (decayPrice (div_pos hk (by norm_num : (0:ℝ)<128)))]
    with N hn hn' hd' A M x s d p hP hg hrun i hi
  obtain ⟨ho,hs,⟨hA,hlog,hφ,hV,_,hcol,_,hv⟩,_,_,_,_,_,_,hdec,_⟩ := hT' A (hn.trans d.fit.low)
  have hA' : 1 ≤ A := by linarith only [hA]
  have hβ' : 1 ≤ β*A := (div_le_iff₀' q.beta).mp (hn'.trans d.fit.low)
  obtain ⟨ha,hq⟩ := spin_caps hA' hθ hθ' (pow_nonneg hV 3) hv
  refine ⟨κ/16,_,hk,(hd'.trans d.fit.low),hD₀,pow_nonneg hV 3,ha,hq,hdec,hv,?_⟩
  refine p.spin_uniform hd hg.le hlog hk (p.spin_gradient_bound (by simp) hβ'
      hφ hκ hg.le hC hV hcol ?_) (pow_nonneg hV 3)
  intro hi' r L k P₀
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have h₁ : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at h₁
  let h := d.room.self_of_nhds
  let y := s.flat_shot p.grid i
  have hk' : k ≤ s.grid.k := y.bound
  have hlt : k ≤ s.grid.firstFace (-β*A) := by
    have hb := p.terminal_levels hi'.le
    change k ≤ s.grid.firstFace (p.grid.atTime p.grid.part.count) at hb
    rwa [p.grid.last] at hb
  obtain ⟨E,hE,hμ,hz⟩ := ho h hk' y.arc (p.terminal_before hi') rfl hx hrun
  refine ⟨E ∪ (h.safe k)ᶜ,hE.union (h.safe_meas hk').compl,
    (measureReal_union_le _ _).trans ((add_le_add hμ (hs h hx hrun k hlt)).trans
      (spin_cover_price m K hA')),?_⟩
  filter_upwards [(ae_restrict_iff' (h.safe_meas hk')).mp hz] with z hzc he
  have hf : z ∈ h.safe k := by simpa using (fun hc => he (Or.inr hc) : z ∉ (h.safe k)ᶜ)
  obtain ⟨hp',h₁,h₂,h₃⟩ := hzc hf (fun h => he (Or.inl h))
  exact ⟨hf,hp',h₁,h₂ (L/8),h₃⟩

theorem spin_patterns_ready
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hd : DecisionJets W φ m B) (hpat : Room.TerminalPatterns W φ m B K) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∀ᶠ D₀ in atTop, ∀ᶠ N in atTop, ∀ {A M : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M)
      (p : FlatBoard d.room.self_of_nhds θ D₀),
      (-A,x,0) ∈ Plate β J A → 0<x.2.1 → Through (s.sample x) P (-β*A) (2*R) →
      ∀ i < p.grid.part.count, p.SpinPatterns i x.2.1 := by
  filter_upwards [spin_track_ready hcover hB family hT hh hδ hβ hd hpat] with R hr
  filter_upwards [hr] with J hj
  intro θ hθ hθ'
  filter_upwards [hj θ hθ hθ'] with D₀ hd
  filter_upwards [hd] with N hn A M x s d p hP hg hrun i hi
  exact (hn d p hP hg hrun i hi).patterns

end Board
end Gauge
end Critical.Shield.Method.Vary
