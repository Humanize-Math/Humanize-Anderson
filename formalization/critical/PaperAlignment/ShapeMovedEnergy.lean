import Critical.AnnulusFreeGradientActivation
import PaperAlignment.ShapeMovedSpatial
import PaperAlignment.ShapeMovedJoint
import PaperAlignment.ShapeDriftControl
import PaperAlignment.ShapeSolveAccount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeMovedEnergyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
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

namespace Room

variable (h : s.Room w)
local instance shapeMovedEnergySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeMovedEnergyBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


set_option Elab.async false
open Shot Alarm.OffBall

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {κ Q ℋ : ℝ}

variable {C : ℝ}
private def moved_patch_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (R C : ℝ)
    (Q : C(UnitTorus,ℝ)) : Prop :=
  let p := (Seed.cover (Real.sqrt_pos.mpr ha)).some
  let t := (Seed.cover (Real.sqrt_pos.mpr hb)).some
  ∀ u, ((p.litNear (fun i => ∃ y, p.label y = i ∧ Q y ≠ 0) (t.center u)
    (R*Real.sqrt a)).card:ℝ) ≤ C

private theorem moved_matching {a b a' b' : ℝ} {ha : 0 < a} {hb : 0 < b}
    {ha' : 0 < a'} {hb' : 0 < b'} {Q Q' : C(UnitTorus,ℝ)}
    (h₁ : a = a') (h₂ : b = b') (h₃ : Q = Q') :
    moved_patch_limit ha hb R C Q → moved_patch_limit ha' hb' R C Q' := by
  subst a' b' Q'
  exact id


open Alarm.OffBall.Source
open TwoLoop.Return.FinitePart (segment)
open Shot.Backheat

theorem segment_layout (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (prof : m.Profiles)
    (hb : 0 < B) (hκ : 0 < κ) (hQ : 0 ≤ Q) (hh : Q+10 ≤ ℋ) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (γ C : ℝ), 0 < γ ∧ γ ≤ η ∧ 0 ≤ C ∧
    ∀ᶠ A in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1),
    ∀ {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) m B A} {w : Input} (h : s.Room w)
      {k : ℕ}, k ≤ s.grid.k → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      LockedTests W (TwoLoop.Return.FinitePart.segment φ ψ tₛ htₛ) (s.lockedSample w.2.1) k κ ℋ →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 4*Real.exp (-Q*A) ∧
        ∀ z ∉ E, h.ActivePrefix z k n (Real.exp (2*γ*A)^2) (Real.exp (-(2*γ)*A)) ∧
          h.ActivePrefix z k n (Real.exp (γ*A)^2) (Real.exp (-γ*A)) ∧
          ThinPrefix s.grid (fun i => h.frozenMask i z) k (Real.exp (γ*A)+2) C := by
  obtain ⟨n,C,γ₀,hC,hγ₀,h₁⟩ := segment_arranged (J:=J) W φ ψ m prof hb hκ hQ hh
  let γ := min η (min (γ₀/2) (β/4))
  have hg : 0 < γ := lt_min hη (lt_min (half_pos hγ₀) (div_pos q.beta (by norm_num)))
  have he : 2*γ ≤ γ₀ := by
    linarith only [show γ ≤ γ₀/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have he' : 2*γ < β := by
    linarith only [hg,show γ ≤ β/4 from (min_le_right _ _).trans (min_le_right _ _)]
  have hg' : 0 < 2*γ := by positivity
  refine ⟨n+1,γ,C,hg,min_le_left _ _,hC,?_⟩
  filter_upwards [h₁ hg (by linarith only [hg,he]),h₁ hg' he,
    segment_sufficient (W:=W) (B:=B) m hg (by linarith only [hg,he']) C n,
    segment_sufficient (W:=W) (B:=B) m hg' he' C n] with A h₁ h₂ h₃ h₄ tₛ htₛ s w h k hk hw hx ht
  have hk' : k ≤ (s.lockedSample w.2.1).r.k := hk.trans_eq (s.mesh_eq w.2.1).1.symm
  obtain ⟨E,hE,hp,hy⟩ := h₁ htₛ h hw hx hk' ht
  obtain ⟨E',hE',hp',hy'⟩ := h₂ htₛ h hw hx hk' ht
  have hu := h₃ h hw.ge
  have hu' := h₄ h hw.ge
  rw [hw] at hu hu'
  refine ⟨E ∪ E',hE.union hE',(measureReal_union_le _ _).trans ((add_le_add hp hp').trans_eq
    (by ring)),?_⟩
  intro z hz
  obtain ⟨F,hF,hF'⟩ := hy z (fun he => hz (.inl he))
  obtain ⟨G,hG,hG'⟩ := hy' z (fun he => hz (.inr he))
  have ht (l : ℕ) (_hl : l ≤ k) := congrFun (s.mesh_eq w.2.1).2 l
  refine ⟨h.covered_prefix (s.mesh w.2.1) hk' hG ht hG' hk (Real.exp_pos _) hC (Real.exp_pos _).le
    hu'.1 (fun i hi => hu'.2.1 i (hi.trans_le hk)) hu'.2.2,
    h.covered_prefix (s.mesh w.2.1) hk' hF ht hF' hk (Real.exp_pos _) hC (Real.exp_pos _).le
    hu.1 (fun i hi => hu.2.1 i (hi.trans_le hk)) hu.2.2,?_⟩
  intro j hj
  let r := s.mesh w.2.1
  exact moved_matching (ha:=r.pos (j+1)) (hb:=r.pos (j+1+1))
    (ha':=s.grid.pos (j+1)) (hb':=s.grid.pos (j+1+1)) (R:=Real.exp (γ*A)+2) (C:=C)
    (ht _ hj.le) (ht _ hj) (hF' _ (Nat.lt_of_succ_lt hj)) (hF.2 j hj)

variable {cap : ℝ} {k : ℕ}
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem capped_at_same (h : s.Room w) (hw : -w.1 = A)
    (hk : k ≤ s.grid.k) (ht : s.grid.logPoint k < -β*A)
    (ho : ∀ j < k, CappedRecord W q m 2 B J cap φ (s.sample w.2.1) j) :
    ∀ j < k, h.PrefixAt j 2 J cap A := by
  subst A
  intro j hj
  let a := s.sample w.2.1
  have hj' := hj.trans_le hk
  obtain ⟨ha,hb,hc⟩ := h.matched_physical s le_rfl rfl hj'.le (s.grid.arc_right j)
    ((s.grid.logPoint_mono hj).trans_lt ht)
  have hd : Real.exp (s.grid.logPoint (j+1))^2 = s.grid.t (j+1) := by
    rw [Mesh.logPoint,min_eq_left (show j+1 ≤ s.grid.k from hj'),Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _)),
      Real.sq_sqrt (s.grid.pos _).le]
  refine ⟨a, s.grid.logPoint (j+1),s.at_length _,hb.trans (h.stage_eq hj'.le),hc,hd,
    (ho j hj).1,ha,(ho j hj).2.1,?_⟩
  have hy := ha.2
  have hf := (ho j hj).2.2
  exact ⟨fun i hi => hf i (by omega),fun y hy _ => hf j (by omega) y hy,
    (hf j (by omega) _ hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

end Room

open Shot.Backheat Room Alarm.OffBall Alarm.OffBall.Source
open Tangent.Radii
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
theorem shape_energy_prefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : shapeProbeWidth W q B m.H K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hc : SegmentClipping W φ ψ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ J : ℝ, ∀ {η : ℝ}, 0 < η → ∃ (n : ℕ) (γ c C : ℝ),
      0 < γ ∧ γ ≤ η ∧ 0 < c ∧ 0 ≤ C ∧ ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State} {τ M : ℝ}
      (d : Board (F.pinned r₀) (-A,x,0) A τ M), (-A,x,0) ∈ Plate β J A →
      Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
        ∀ {j}, j ≤ Tangent.Radii.count A A τ →
          d.TamePrefix j n K γ c C (max 0 (historyExponent m+22)) := by
  let ζ₀ := plateDepth (frozenExponent q m.H K)
  have hα : 0 ≤ 64*ζ₀.val := by have := Spatial.Deep.depth_pos ζ₀; positivity
  obtain ⟨K',hK,hm',hk⟩ := MeanPath.alarm_budget q.beta hβ
  have hk' : 8*(10*q.setup.δ)*K' < 1/100 := by
    have hh : q.setup.δ ≤ β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((segment_peel_control W φ ψ m 2 (by norm_num) family hB hT).and
    (segment_all_inward W φ ψ m 2 (by norm_num) family hh hB hδ hβ hT)).exists
  obtain ⟨D,hD,hu⟩ := shape_given_probes W q B zero_lt_one K
    (le_max_left 0 (historyExponent m+22)) hw hL family
  filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)).eventually hin] with R hr
  intro J η hη
  obtain ⟨e,he⟩ := hpeel (2*J) (6*(2*R))
  obtain ⟨κ,hκ,hp⟩ := he.stopped_tests (by norm_num) hB family hα hc hT hh hK hk' hm'
  have hs := Spatial.Deep.segment_scarcity he (by norm_num) hB family hc hT hh hK hk' hm'
  have hcost : 6*ζ₀.val+10 ≤ 64*ζ₀.val := by linarith only [ζ₀.property]
  obtain ⟨n,γ,C,hγ,hγ',hC,hLayout⟩ := segment_layout (J:=2*J) W φ ψ m family.profiles hB hκ
    (by have := Spatial.Deep.depth_pos ζ₀; positivity : (0:ℝ) ≤ 6*ζ₀.val) hcost hη
  refine ⟨n,γ,γ,C,hγ,hγ',hγ,hC,?_⟩
  filter_upwards [hr (2*J) (6*(2*R)) le_rfl,hp,hu,
    segment_total_prefix hs (half_pos (saving_pos hγ n)) hD,hLayout,
    Method.meshes hL q.setup,eventually_ge_atTop (4:ℝ)] with A hi ht hu' hpan ha hmesh hl
  intro F rₛ x τ M d hx hv j hj
  let s := F.pinned rₛ
  let g := d.room.self_of_nhds
  have hw : -(-A,x,(0:State)).1 = A := neg_neg A
  have hg : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hx.2.2
  have hk := (s.scheduled d.fit d.small hj).bound
  have hy : s.grid.logPoint (level s A τ j) ≤ -A/100 := (s.scheduled d.fit d.small hj).arc.1.trans (d.radius_upper hj)
  have hβ' : s.grid.logPoint (level s A τ j) < -β*A := by
    linarith only [hy,s.pos,mul_le_mul_of_nonneg_right hβ s.pos.le]
  have hlen := s.at_length x
  have hav := s.valid hg
  obtain ⟨hkh,hfh,hgh⟩ := g.lockedTests_of_same hw hk hβ'
  rw [s.rolling_at_base] at hv
  obtain ⟨h₁,h₂⟩ := ht rₛ.property hlen hav (hi rₛ.property _ hlen hav) hv hkh (hfh.trans_le hy)
  obtain ⟨E,hE,hp',ha'⟩ := hpan rₛ.property g hk (Real.exp_pos _).le (le_refl A)
    (fun _ hj => hu' g hj) (g.capped_at_same hw hk hβ' h₂)
  obtain ⟨F',hF,hv',hz⟩ := ha rₛ.property g hk hw hg (hgh h₁)
  refine ⟨hk,E ∪ F',hE.union hF,(measureReal_union_le _ _).trans ((add_le_add hp' hv').trans ?_),?_⟩
  · have hf : 256*(frozenExponent q m.H K+12) ≤ ζ₀.val := le_max_right _ _
    have hq : 256*(historyExponent m+64) + 2 ≤ 5*ζ₀.val := by
      rw [frozenExponent_eq] at hf
      linarith only [hf,mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
    have hx : 1 + 4 ≤ Real.exp (2*A) := by linarith only [hl,Real.add_one_le_exp (2*A)]
    rw [←one_add_mul]
    refine (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hq s.pos.le,mul_nonneg (Spatial.Deep.depth_pos ζ₀).le s.pos.le]
  intro z hnot
  obtain ⟨h₃,h₄,h₅⟩ := hz z (fun he => hnot (.inr he))
  have hK : RateProbes s K := by
    intro i hi y u
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ zero_lt_one y _)
      (hmesh s.grid i hi y u)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  refine ⟨hK,?_,Real.exp (γ*A),Real.one_le_exp_iff.mpr (mul_nonneg hγ.le s.pos.le),le_rfl,h₅⟩
  refine g.merge_prefix hk (by linarith only [hl]) hw.ge hγ (saving_pos hγ n) ?_ ?_ ?_
  · rw [hw]; exact h₃
  · rw [hw]; exact h₄
  · rw [hw]; exact ha' z (fun he => hnot (.inl he))

end Board
end Gauge
end Critical.Shield.Method.Vary
end