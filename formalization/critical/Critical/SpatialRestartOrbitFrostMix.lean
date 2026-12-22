import Critical.SpatialRestartOrbitIce

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostMixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance orbitFrostMixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitFrostMixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


local notation "head₁" => s.grid.firstFace y
local notation "r₁" => A^(θ/2:ℝ)



theorem frost_test (q : Plan β) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (a : FrostLensCharges q) (c D : ℝ) :
    ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} {h : s.Room w} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      ReadySwitch s →
      ∀ {k : ℕ} {X : Column} {v : Input} {σ H Y r R y : ℝ} (u : s.Shot y),
      b.EarlierSize k X v σ H c → 0 < H → H ≤ Y →
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace y)))
        (b.earlierMark k X v σ u) (h.contact u.bound u.arc).positive Y →
      y ≤ -β*A → A^32*Real.exp y ≤ r → r ≤ R → R ≤ D*A*r →
      b.EarlierTest k X v σ u H c r Y a.κ R := by
  obtain ⟨γ,hγ,hs⟩ := scheduled_slot q Ω
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) β q.beta).const_mul 2304
  rw [mul_zero] at he
  filter_upwards [hs,guard_fee hγ a.hκ c D,eventually_ge_atTop (20000000:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with A hs hc hA ht P W φ B m s w h θ D₀ b hR k X v σ H Y r R y u
      hv hH hY hy hterm hr hr' hu
  have hp := Real.exp_pos y
  have ha := s.pos
  have hy' : 1 ≤ A := by linarith only [hA]
  have hb : 20000000*(A^3*Real.exp y) ≤ R := by
    refine le_trans ?_ (hr.trans hr')
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
      (pow_nonneg ha.le 3)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ hy' (by decide : 4 ≤ 32))) hp.le
  refine ⟨hy,?_,hb⟩
  have hl : 9*(256*(A^3*Real.exp y)) ≤ 1 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
    have hu' := Real.exp_le_exp.mpr hterm
    linarith only [ht,mul_le_mul_of_nonneg_left hu' (pow_nonneg ha.le 3)]
  have hs' := hs h u.bound u.arc hR hl
  refine ⟨_,_,hs',hc ((by positivity : 0 < A^32*Real.exp y).trans_le hr)
    hu hH hY ?_⟩
  exact (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
    ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv.1)))

def frostTransfer (a : FrostLensCharges q) (A c H S t Y R : ℝ) :=
  liveError A c H (a.D+a.L) a.γ a.T a.ε S ((Real.exp t)^2) +
    legCost a.hκ a.L (Real.exp t) S Y R

theorem frost_remote (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (u₀ : s.Shot y) (hi : (head₁) ≤ l) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hv : b.EarlierSize k X v a H c) (hH : 0 < H)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hp : Alarm.Thermal.Slender t) {Y : ℝ} (a₀ : FrostLensCharges q) (hb : 128*(h.contact u₀.bound u₀.arc).S ≤ (Real.exp t)^2)
    (hh : b.EarlierTest k X v a u₀ H c (Real.exp t) Y a₀.κ R)
    (p : Ends) (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2)
    (hx : R/240 ≤ dist p.1 p.2) :
    let Q := terminalCalm h (head₁) l p.1 t
    let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
    let B₀ := frostTransfer a₀ A c H (h.contact u₀.bound u₀.arc).S t Y R
    Capped ((ν₀).restrict Q) 4 V B₀ := by
  intro Q V B₀
  let o := h.contact u₀.bound u₀.arc
  let a' := h.contact hl.le ht
  let f := frostExit a' o
  let g := b.earlierRead k X v a u₀ (f p.1) (f p.2)
  have hQ : MeasurableSet Q := terminalCalm_measurable h _ hl.le _ _
  have hQL : Q ⊆ h.safe l := fun _ hz => hz.1
  have hQ' : Q ⊆ h.safe (head₁) := hQL.trans (Shot.later_safe h hi)
  have hr₀ := Real.exp_pos t
  have ht₀ : a'.S = (Real.exp t)^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hb' : o.S ≤ a'.S := by unfold o; linarith only [ht₀,hb,(h.contact u₀.bound u₀.arc).positive]
  obtain ⟨hl₁,_⟩ := a₀.legs h u₀.bound hl.le u₀.arc ht hp (hb.trans_eq ht₀.symm)
  have h₀' := hv.frost_approx hd hs u₀ hr hβ hi hl.le ht p hxy hp.1 a₀.hD a₀.hγ
    a₀.hL a₀.hκ (a₀.shell h hl.le ht hp) hl₁
    (fun {_ _} hz => a₀.patch h hi hl.le u₀.arc ht hp hz hb')
  let B₁ := legCost a₀.hκ a₀.L (Real.exp t) o.S Y R
  change Capped ((ν₀).restrict Q) 128 (fun z => V z - g z)
    (liveError A c H (a₀.D+a₀.L) a₀.γ a₀.T a₀.ε o.S a'.S) at h₀'
  rw [ht₀] at h₀'
  have remote (hxy' : R/240 ≤ dist p.1 p.2) : Capped ((ν₀).restrict Q) 128 g B₁ :=
    (b.earlier_trace_remote u₀ (hi.trans_lt hl) hv hH hh hxy' a₀.hκ hr₀ hp.1 a₀.hL
      (F:=f p.1) (G:=f p.2) (hl₁ p.1) (hl₁ p.2)).mono_measure
      (Measure.restrict_mono hQ' le_rfl)
  exact joined_single hQ h₀' (remote hx)

theorem frost_mix (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (u₀ : s.Shot y) (hi : (head₁) ≤ l) (hl : l < s.grid.k) (ht : t ∈ s.grid.arc l)
    (hw : A ≤ -w.1) (hk : (level) k ≤ l) (hθ : 0 < θ)
    (hφ : 2*φ.radius ≤ (r₁)) (hm' : m.d.φ.radius ≤ (r₁)) (ha' : m.dependency ≤ A)
    (hR' : 80*(r₁)*Real.exp t ≤ R)
    (hv : b.EarlierSize k X v a H c) (hH : 0 < H)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hp : Alarm.Thermal.Slender t) {Y : ℝ} (a₀ : FrostLensCharges q) (hb : 128*(h.contact u₀.bound u₀.arc).S ≤ (Real.exp t)^2)
    (hh : b.EarlierTest k X v a u₀ H c (Real.exp t) Y a₀.κ R)
    (p : Ends) (hxy : dist p.1 p.2 ≤ A^3*Real.exp t/2)
    (he : ∀ᵐ z ∂twins W (testing R p.1),
      z.1 ∈ terminalCalm h (head₁) l p.1 t → z.2 ∈ terminalCalm h (head₁) l p.1 t →
      ∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) p.1) →
        s.potentialAt l w z.1 (v:H₀) = s.potentialAt l w z.2 (v:H₀)) :
    let Q := terminalCalm h (head₁) l p.1 t
    let V := h.frostLive hl.le ht v ((b.terminalMotion k X).response l) a p
    let B₀ := frostTransfer a₀ A c H (h.contact u₀.bound u₀.arc).S t Y R
    (2*R ≤ dist p.1 p.2 → Capped ((ν₀).restrict Q) 4 V B₀) ∧
    Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
      (2*B₀) := by
  intro Q V B₀
  let o := h.contact u₀.bound u₀.arc
  let a' := h.contact hl.le ht
  let f := frostExit a' o
  let g := b.earlierRead k X v a u₀ (f p.1) (f p.2)
  have hQ : MeasurableSet Q := terminalCalm_measurable h _ hl.le _ _
  have hQL : Q ⊆ h.safe l := fun _ hz => hz.1
  have hQ' : Q ⊆ h.safe (head₁) := hQL.trans (Shot.later_safe h hi)
  have hR : 0 ≤ R := by
    have := s.pos
    have := Real.exp_pos y
    exact le_trans (by positivity) hh.diameter
  have hr₀ := Real.exp_pos t
  have ht₀ : a'.S = (Real.exp t)^2 := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
  have hb' : o.S ≤ a'.S := by unfold o; linarith only [ht₀,hb,(h.contact u₀.bound u₀.arc).positive]
  obtain ⟨hl₁,hl₂⟩ := a₀.legs h u₀.bound hl.le u₀.arc ht hp (hb.trans_eq ht₀.symm)
  have h₀' := hv.frost_approx hd hs u₀ hr hβ hi hl.le ht p hxy hp.1 a₀.hD a₀.hγ
    a₀.hL a₀.hκ (a₀.shell h hl.le ht hp) hl₁
    (fun {_ _} hz => a₀.patch h hi hl.le u₀.arc ht hp hz hb')
  let B₁ := legCost a₀.hκ a₀.L (Real.exp t) o.S Y R
  change Capped ((ν₀).restrict Q) 128 (fun z => V z - g z)
    (liveError A c H (a₀.D+a₀.L) a₀.γ a₀.T a₀.ε o.S a'.S) at h₀'
  rw [ht₀] at h₀'
  have remote (hxy' : R/240 ≤ dist p.1 p.2) : Capped ((ν₀).restrict Q) 128 g B₁ :=
    (b.earlier_trace_remote u₀ (hi.trans_lt hl) hv hH hh hxy' a₀.hκ hr₀ hp.1 a₀.hL
      (F:=f p.1) (G:=f p.2) (hl₁ p.1) (hl₁ p.2)).mono_measure
      (Measure.restrict_mono hQ' le_rfl)
  have h₁ := Twin.first ν₀ (OffBall.rawInfo W (testing R p.1)).le
  have h₂ := Twin.second ν₀ (OffBall.rawInfo W (testing R p.1)).le
  refine ⟨fun hxy' => joined_single hQ h₀' (remote (by linarith only [hR,hxy'])),
    joined_twins h₁ h₂ hQ h₀' ?_⟩
  rcases le_total (R/240) (dist p.1 p.2) with hf | hf
  · exact cap_on_twins h₁ h₂ hQ (remote hf)
  have tr (x : UnitTorus) (hx : dist p.1 x ≤ R/240) :
      ∀ᵐ z ∂(twins W (testing R p.1)).restrict (Q ×ˢ Q), LocalLeg
        (warm_pos o.positive) (f x z.1 - f x z.2) x (Real.exp t) a₀.κ
          (a₀.L/o.S^2 * quietRate a₀.κ R (Real.exp t)) := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (hQ.prod hQ)] with z hz hz'
    exact hl₂ hR hx (hz hz'.1 hz'.2)
  exact b.earlier_trace_nearby hd u₀ hi hl ht hw hk hθ hφ hm' ha' hR' hv hH hh hf a₀.hκ hr₀
    hp.1 a₀.hL (F:=f p.1) (G:=f p.2) hQL (hl₁ p.1) (hl₁ p.2)
      (tr _ (by rw [dist_self]; positivity)) (tr _ hf)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
