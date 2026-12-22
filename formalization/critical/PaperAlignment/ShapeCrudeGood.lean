import PaperAlignment.ShapeMovedEnergy
import PaperAlignment.ShapeMovedPowerGrid
import PaperAlignment.ShapeMovedColumns
import PaperAlignment.ShapeMovedPrices
import PaperAlignment.ShapeSweepBroad
import Critical.AnnulusFreeCrudeGood
import Critical.AnnulusBallTrialSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeCrudeGoodFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2150000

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

open Shot.Backheat Room Alarm.OffBall Alarm.OffBall.Source Alarm.Selection
open Tangent.Radii
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
open Channel Spatial.Quartic Shot

/-- Keep one extra unit of exponential decay for the simultaneous heat-column test. -/
private theorem shape_jump_prefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
          let k := level (F.pinned r₀) A τ j
          ∃ h : k ≤ (F.pinned r₀).grid.k, ∃ E, MeasurableSet E ∧
            (ν₀).real E ≤ Real.exp (-256*((historyExponent m+65)*A)) ∧
            ∀ z ∉ E, d.room.self_of_nhds.TightAt h z n K γ c C (max 0 (historyExponent m+22)) := by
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
    have hq : 256*(historyExponent m+65) + 2 ≤ 5*ζ₀.val := by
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


/-- The heat column tolerance θ can be chosen independently of the mesh exponent τ. -/
theorem shape_terminal_samples16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hw : shapeProbeWidth W q B m.H K ≤ m.C)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hc : SegmentClipping W φ ψ (64*(Spatial.Deep.bump (plateDepth (frozenExponent q m.H K))).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R in atTop, ∀ J : ℝ,
    ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ, ∀ᶠ A in atTop,
    ∀ {τ M : ℝ}, ∀ {F : ShapeGauges W φ ψ m B A} {r₀ : Icc (0:ℝ) 1} {x : State}
      (d : Board (F.pinned r₀) (-A,x,0) A τ M),
      (-A,x,0) ∈ Plate β J A → Through ((F.pinned r₀).rolling A x) P (-A/100) (2*R) →
      ∀ {j} (hj : j ≤ Tangent.Radii.count A A τ),
      ∀ {κ : ℝ}, 0 < κ → κ ≤ b → ∃ E, MeasurableSet E ∧
        (ν₀).real E ≤ Real.exp (-256*((historyExponent m+65)*A)) ∧ ∀ z ∉ E,
          d.room.self_of_nhds.SingleRows (d.site hj) (level (F.pinned r₀) A τ j) n κ
            (Tangent.Radii.radius A A τ j) A θ z := by
  obtain ⟨b,hb,hb'⟩ := Room.shape_single_columns W m B hL
  refine ⟨b,hb,?_⟩
  have ha := segment_gather16 W φ ψ m hB family hc K hw hL hT hh hδ hβ
  filter_upwards [ha] with R hr
  intro J θ hθ hθ' n
  let χ := inputPower θ n
  have hχ : 0 < χ := inputPower_pos hθ n
  filter_upwards [hb' hθ hθ' n,hr (2*J) hχ pulseCost16_pos,eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop (100*(2*Real.pi))]
    with A hn hA h₂ hm τ M F rₛ x d hp hc j hj κ hk hb''
  let s := F.pinned rₛ
  have he := s.scheduled d.fit d.small hj
  have hy := d.radius_upper hj
  have hg : Trajectory.Body.Safe β (2*J) A x := by simpa only [neg_neg] using hp.2.2
  obtain ⟨E,hE,hμ,ha⟩ := hA rₛ.property d.room.self_of_nhds he.bound he.arc (neg_neg A) hg hy hc
  refine ⟨E,hE,hμ.trans ?_,?_⟩
  · have hf : 256*(frozenExponent q m.H K+12) ≤
        (plateDepth (frozenExponent q m.H K)).val := le_max_right _ _
    have hq : 256*(historyExponent m+65) ≤ 5*(plateDepth (frozenExponent q m.H K)).val := by
      rw [frozenExponent_eq] at hf ⊢
      linarith only [hf,mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hq s.pos.le])
  have ht : A^χ ≤ (A^χ)^8 :=
    le_self_pow₀ (Real.one_le_rpow d.fit.positive.le hχ.le) (by decide)
  have hπ := Real.pi_pos
  have hle : Real.exp (Real.log (Tangent.Radii.radius A A τ j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (hy.trans (by linarith only [s.pos] : -A/100 ≤ 0))
  have hl : 2*Real.pi*Real.exp (Real.log (Tangent.Radii.radius A A τ j)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [hm,Real.add_one_le_exp (A/100)]
  intro z hz
  have hc' := hn le_rfl d.room.self_of_nhds he.bound he.arc hle hl hk hb'' ((ha z hz).rows
    d.room.self_of_nhds hle ht)
  rw [Real.exp_log (d.fit.pos hj)] at hc'
  exact hc'

open Spatial.Fourth Tangent.FreeSum
variable {γ c ξ κ C : ℝ}

private theorem shape_beam_charges (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (K : ℝ)
    (n : ℕ) (hγ : 0 < γ) (hc : 0 < c) (hC : 0 ≤ C) (hξ : 22 ≤ ξ)
    (hk : 0 < κ) (hκ : 2*κ*m.C ≤ 1) (hm : 0 < m.C) {θ : ℝ} (hθ : 0 < θ) (hu : θ ≤ 1) :
    ∀ᶠ A in atTop, ∀ {u : Icc (0:ℝ) 1} {s : Gauge W (TwoLoop.Return.FinitePart.segment φ ψ u.val u.property) m B A} {w : Input} (h : s.Room w)
      {k : ℕ} (ht : k ≤ s.grid.k), A ≤ -w.1 → 1 ≤ w.2.1.2.1 * A →
      ∀ n₀ : ℕ, k < n₀ →
      ∀ᵐ z ∂ν₀, z ∈ h.safe k → h.TightAt ht z n K γ c C ξ →
        h.FullMoments k z κ (probeMoment A θ n) →
        ∀ {d r : ℝ}, 1 ≤ d → 0 < r → r ≤ 1/2 → Real.sqrt (s.grid.t k) ≤ r →
          h.data.i.ε * (TwoLoop.Return.FinitePart.segment φ ψ u.val u.property).radius ≤ d*r →
          (∃ d : ℝ, 1 ≤ d ∧ (k:ℝ) ≤ d ∧
              ThinPrefix s.grid (fun i => h.frozenMask i z) k (d+2) C) ∧
          h.EnergyBound (coord n₀) k (w.2.1.2.1*gradientSize A θ) z ∧
          ∀ L : ℝ, h.beamLedger n₀ k z (κ/d/8) r (w.2.1.2.1*gradientSize A θ) L := by
  let δ := min (min 1 (κ*m.C/4)) (min γ c)
  have hd : 0 < δ := lt_min (lt_min zero_lt_one (by positivity)) (lt_min hγ hc)
  have h₁ : δ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : 4*δ ≤ κ*m.C := by
    have hh : δ ≤ κ*m.C/4 := (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hh]
  have h₃ : δ ≤ γ := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [shape_plane_universal (W:=W) (B:=B) φ ψ m,shape_link_reserve (W:=W) (B:=B) m hk C hd h₃ h₂,
    charge_power m hk C n hθ hu (κ/8),eventually_ge_atTop (1:ℝ),
    cube_allowance hc q.setup.loss.K,eventually_ge_atTop (2*periodHeat4Real_uniform.choose),
    eventually_ge_atTop (sizeRate (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) + sizeRate m.d.φ),eventually_ge_atTop (responseGain m),
    eventually_ge_atTop (8*κ)] with A hc₁ hc₂ hp hn hb₀ hA hL hR hA' u s w h k hgrid hw hga n₀ hi
  letI : NeZero n₀ := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hi)⟩
  obtain ⟨hZ,hz,he,hpb⟩ := hp
  have hb := hc₂ (s:=s) (J:=n) hgrid hZ hz he
  have hcount : (k:ℝ) ≤ Real.exp (c*A) := by
    refine le_trans ((Nat.cast_le.mpr hgrid).trans s.grid.count) (le_trans ?_ hb₀)
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hn (by decide)) q.setup.loss.pos.le
  filter_upwards [h.resolved_safe n₀ hgrid] with z hres
  intro hs hpre hmol d r h₀ hr hu ht hε
  have hcost := hc₁ (r:=u) h hw (coord n₀) (coord_le _) K hpre.1
  have hr' : r ≤ d*r := le_mul_of_one_le_left hr.le h₀
  have hf (L : ℝ) := hpre.rates hga hcost hC hξ hA hL hR hk hκ hA' h₄ h₁ le_rfl
    hZ hpb hb (ht.trans hu) (hr.trans_le hr') (by linarith only [ht,hr,hr']) hε
    hi (hres hs) hmol L
  obtain ⟨d₀,hd₀,hb₀,hthin⟩ := hpre.2.2
  exact ⟨⟨d₀,hd₀,hcount.trans hb₀,hthin⟩,(hf 0).1,fun L => h.beam_shift16 (hf L).2⟩


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem shape_jump_gain {δ θ g : ℝ} (hd : 0 < δ) (ht : 0 < θ) (ht' : θ ≤ δ)
    (hN : 2 ≤ N) (ha : N ≤ A) (ha' : A ≤ 2*N) (hg : 0 ≤ g)
    (hc : Real.exp (4*κ) ≤ N^(δ/2)) :
    Real.exp (4*κ)*(g*(gradientSize A θ)^3) ≤ g*N^δ := by
  have hn : 1 ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn
  have hA := hp.trans_le ha
  have hi : A ≤ N^2 := ha'.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hN hp.le)
  have he : (gradientSize A θ)^3 ≤ N^(δ/2) := by
    unfold gradientSize Tangent.FreeSum.localCap
    rw [←Real.rpow_mul_natCast hA.le]
    refine (Real.rpow_le_rpow hA.le hi (by positivity)).trans ?_
    rw [←Real.rpow_natCast_mul hp.le]
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    push_cast
    linarith only [ht',hd]
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ hg
  have h₀ : 0 ≤ gradientSize A θ := by unfold gradientSize Tangent.FreeSum.localCap; positivity
  refine (mul_le_mul hc he (pow_nonneg h₀ 3) (by positivity)).trans_eq ?_
  rw [←Real.rpow_add hp,add_halves]

/-- Simultaneous all-coordinate estimate with a fixed, arbitrarily small
power of the physical length. The exception set is independent of n. -/
theorem shape_jump_good (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) {K : ℝ} (broad : Critical.Shape.Sweep.Broad W φ ψ m B K)
    (J : ℝ) :
    ∀ᶠ R in atTop, ∀ {δ : ℝ}, 0 < δ → ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ A in atTop,
    ∀ {F : ShapeGauges W φ ψ m B A} {r : Icc (0:ℝ) 1} {x : State} {θ M : ℝ}
      (d : Board (F.pinned r) (-A,x,0) A θ M), (-A,x,0) ∈ Plate β J A →
      0 < x.2.1 → Through ((F.pinned r).rolling A x) P (-A/100) (2*R) →
      ∀ {j} (hj : j ≤ Tangent.Radii.count A A θ),
        let k := level (F.pinned r) A θ j
        let h := d.room.self_of_nhds
        h.data.i.ε * (TwoLoop.Return.FinitePart.segment φ ψ r.val r.property).radius ≤ Tangent.Radii.radius A A θ j →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((historyExponent m+64)*A)) ∧
          ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
            h.LocalJump n k z (d.site hj) κ (Tangent.Radii.radius A A θ j) (x.2.1*A^δ) := by
  obtain ⟨b,hb,hs⟩ := shape_terminal_samples16 W φ ψ m hB family K
    broad.width broad.localized broad.bump hT hh hδ hu
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ broad.width
    unfold shapeProbeWidth
    have hh := (shape_frozen_ritz (W:=W) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  filter_upwards [hs,shape_jump_prefix W φ ψ m hB family K broad.width broad.localized
    broad.spatial hT hh hδ hu] with R hs hp
  intro δ hd
  let η := min δ 1
  have hη : 0 < η := lt_min hd zero_lt_one
  have hη' : η ≤ 1 := min_le_right _ _
  obtain ⟨n,γ,c,C,hγ,_,hc,hC,hb'⟩ := hp J zero_lt_one
  let κ := min b (1/(2*m.C))
  have hk : 0 < κ := by unfold κ; positivity
  have hκ : 2*κ*m.C ≤ 1 := by
    rw [mul_comm 2 κ,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hk' : 0 < κ/8 := by positivity
  refine ⟨κ/8,hk',?_⟩
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [hb',hs J hη hη' n,shape_beam_charges W φ ψ m B K n hγ hc hC hξ hk hκ hm hη hη',
    gradient_budget q.setup (TwoLoop.Return.FinitePart.segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) hk' hη C 1,
    (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).eventually
      (eventually_ge_atTop (Real.exp (4*(κ/8))))] with A he hs ha hn hex
  intro F r x θ M d hP hg hrun j hj k h hε
  obtain ⟨hgrid,E,hE,hp,hp'⟩ := he d hP hrun hj
  obtain ⟨E',hE',hq,hq'⟩ := hs d hP hrun hj hk (min_le_left _ _)
  obtain ⟨hsmall,hscale,_,_⟩ := d.exposure_radius hP hj hn.1 hn.2.2.1
  obtain ⟨hA,_,_,hG,_,hcol,_⟩ := hn
  have hpos := d.fit.pos hj
  have hga : 1 ≤ x.2.1*A := by rw [mul_comm];exact d.origin_lower hP
  refine ⟨E ∪ E',hE.union hE',(measureReal_union_le _ _).trans ((add_le_add hp hq).trans ?_),?_⟩
  · rw [←two_mul]
    have htwo : 2 ≤ Real.exp (256*A) := by linarith only [hA,Real.add_one_le_exp (256*A)]
    refine (mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le).trans ?_
    rw [←Real.exp_add,Real.exp_le_exp]
    exact le_of_eq (by ring)
  intro n₀ hi
  letI : NeZero n₀ := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hi)⟩
  have hz := ha (u:=r) h hgrid (by simp) hga n₀ hi
  filter_upwards [ae_restrict_mem (h.safe_meas hgrid),ae_restrict_of_ae hz,
    ae_restrict_of_ae (h.local_jump n₀ hgrid)] with z hz ht hjump hnot
  have hrows := hq' z (fun he => hnot (.inr he))
  obtain ⟨h₁,h₂,h₃⟩ := ht hz (hp' z (fun hh => hnot (.inl hh)))
    hrows.1 (le_refl (1:ℝ)) hpos hsmall hscale (by rw [one_mul]; exact hε)
  have hcols : h.JumpColumns n₀ k z (d.site hj) κ (Tangent.Radii.radius A A θ j) C (gradientSize A η) := by
    rw [div_one] at h₃
    exact ⟨h₁,h₂,h₃ _,fun y => (hrows.2 y).1⟩
  have hscale' := hscale.trans (le_mul_of_one_le_left hpos.le (by norm_num : (1:ℝ) ≤ 2))
  obtain ⟨hcharge⟩ := hcols.charges hgrid hpos hsmall (d.site_time hj) hscale' hε hk hg.le hC hG hcol
  exact (hjump hz _ hk' hpos (d.site_time hj) (mul_nonneg hg.le (pow_nonneg hG 3)) hcharge).mono
    (shape_jump_gain hd hη (min_le_left _ _) (by linarith only [hA]) le_rfl (by linarith only [hA]) hg.le hex)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
