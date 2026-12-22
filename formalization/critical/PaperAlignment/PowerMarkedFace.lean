import PaperAlignment.PowerMarkedSamples
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedFaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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

namespace Room


variable (h : s.Room w)
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel



/-- An arbitrary arc of the working grid. At an insertion point strictly
before the terminal time, both adjacent arcs qualify. -/
structure MarkSite (s : Gauge W φ m B A) (t : ℝ) where
  k : ℕ
  bound : k ≤ s.grid.k
  arc : t ∈ s.grid.arc k
  before : s.grid.logPoint k < -β*A

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem mark_before {k : ℕ} (ht : s.grid.logPoint k < -β*A) :
    k ≤ s.grid.firstFace (-β*A) := by
  have hend : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have hl := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hend
  by_contra! h
  exact (not_le_of_gt ht) ((s.grid.first_spec hl hend.ge).2.2.trans (s.grid.logPoint_mono h))

def MarkSite.ofArc {k : ℕ} (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k) (hy : t < -β*A) :
    MarkSite s t :=
  ⟨k,hk,ht,ht.1.trans_lt hy⟩

def MarkSite.ofShot (hB : 0 < B) (y : s.Shot t) (hy : t ≤ -β*A) : MarkSite s t :=
  ⟨_,y.bound,y.arc,face_before_end hB hy rfl⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem mark_scale {k : ℕ} {x : State} (h : s.Room (-A,x,0)) (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k)
    (hy : t ≤ -β*A) (he : s.grid.logPoint k < -β*A) (ha : 1 ≤ β*A) :
    Real.exp t ≤ 1/2 ∧ (h.contact hk ht).S = (Real.exp t)^2 ∧
      Real.sqrt (s.grid.t k) ≤ Real.exp t ∧ k < s.grid.firstFace (-β*A)+1 := by
  have hz : Real.log (Real.sqrt (s.grid.t k)) ≤ t := by
    simpa only [Mesh.logPoint,min_eq_left hk] using ht.1
  have hl := (Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (s.grid.pos _))).mp hz
  refine ⟨?_,?_,hl,Nat.lt_succ_of_le (mark_before he)⟩
  · have hx : 2 ≤ Real.exp (β*A) := by linarith only [ha,Real.add_one_le_exp (β*A)]
    refine (Real.exp_le_exp.mpr hy).trans ?_
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hx
  · change Real.exp (- -t)^2 = _
    rw [neg_neg]

theorem terminal_face16 (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (K : ℝ) (hpow : Surface16 (plateDepth (frozenExponent q m.H K)) W φ m B) (hc : Clipping W φ (64*(plateDepth (frozenExponent q m.H K)).val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hs : DecisionJets W φ m B)
    (hK : Gauge.sensorWidth W φ m B K ≤ m.C) (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    let ζ₀ := plateDepth (frozenExponent q m.H K)
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∀ n : ℕ, ∃ κ : ℝ, 0 < κ ∧ 2*κ*m.C ≤ 1 ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → s.grid.logPoint k < -β*A → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-(5*ζ₀.val)*A) ∧
          ∀ z ∉ E, ∀ {κ' : ℝ}, 0 < κ' → κ' ≤ κ →
            h.SingleRows (h.contact hk ht) k n κ' (Real.exp t) A θ z := by
  intro ζ₀
  obtain ⟨b,hb,hb'⟩ := single_columns W φ m B hloc
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  let κ := min b (1/(2*m.C))
  have hk : 0 < κ := by unfold κ; positivity
  have hκ : 2*κ*m.C ≤ 1 := by
    rw [mul_comm 2 κ,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [horizon16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc] with R hr
  filter_upwards [hr] with J hJ
  intro θ hθ hθ' n
  refine ⟨κ,hk,hκ,?_⟩
  have hχ := inputPower_pos hθ n
  filter_upwards [hJ hχ,hb' hθ hθ' n,eventually_ge_atTop (2*Real.pi/β)]
    with A ha hb hA s x h k hk t ht hy hface hx hf
  obtain ⟨E,hE,hp,he⟩ := ha h hk ht hy hface hx hf
  have ht' : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr (hy.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le))
  have hπ : 2*Real.pi*Real.exp t ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb := (div_le_iff₀ q.beta).mp hA
    linarith only [hb,Real.add_one_le_exp (β*A)]
  have hs₀ : A^(inputPower θ n) ≤ (A^(inputPower θ n))^8 :=
    le_self_pow₀ (Real.one_le_rpow (by linarith only [s.large]) hχ.le) (by decide)
  refine ⟨E,hE,hp,?_⟩
  intro z hz κ' h₁ h₂
  exact hb le_rfl h hk ht ht' hπ h₁ (h₂.trans (min_le_left _ _)) ((he z hz).rows h ht' hs₀)

/-- The good event at a fixed time is chosen before the number of noise coordinates.
The endpoint and the intermediate sites use the same moment estimates. -/
theorem marked_faces {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 →
    ∃ C κ : ℝ, 0 ≤ C ∧ 0 < κ ∧
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ -β*A → s.grid.logPoint k < -β*A → Trajectory.Body.Safe β J A x →
        Through (s.sample x) P (-β*A) R →
        ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
          ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
            h.MarkedColumns n k z (h.contact hk ht) κ (Real.exp t) C (gradientSize A θ) := by
  obtain ⟨hc,hpow⟩ := Room.power_inputs W φ m hB family
    (ζ₀:=plateDepth (frozenExponent q m.H K)) g.spatial_plus hT hh hδ hβ
  have hK : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans g.width
  have hs : DecisionJets W φ m B := sensor_jets W φ m B
  have hloc := g.localized
  have hfixed := Room.charged_horizon W φ m hB family K hc hT hh hδ hβ hs hK hloc
  have hm : 0 < m.C := by
    refine lt_of_lt_of_le ?_ hK
    unfold sensorWidth
    have hh := (frozen_ritz (W:=W) (φ:=φ) (B:=B) q.setup.pos zero_lt_one K).choose_spec.choose_spec.2.1
    exact div_pos (by positivity) hh
  obtain ⟨l₀,hsc,hin⟩ := (hpow.and
    (all_inward W φ m 2 (by norm_num) family hh hB hδ hβ hT)).exists
  obtain ⟨b₀,hb₀,hmark⟩ := marked_eighth (Ω:=Ω) q
  filter_upwards [hin,hfixed,terminal_face16 W φ m hB family K hpow hc hT hh hδ hβ hs hK hloc]
    with R hr₁ hr hr'
  filter_upwards [hr₁,hr,hr'] with J hj₁ hj hj'
  intro θ hθ hu
  obtain ⟨n,γ,c,C,hγ,hc,hC,h⟩ := hj
  obtain ⟨κ,hk,hκ,hw⟩ := hj' hθ hu n
  let d := max (radiusFactor16 φ B) (κ/b₀)
  have hd₀ : radiusFactor16 φ B ≤ d := le_max_left _ _
  have hd : 1 ≤ d := (le_max_left _ _).trans hd₀
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hlo : 0 < κ/d := by positivity
  have hhi : κ/d ≤ κ := div_le_self hk.le hd
  have hd₁ : κ/d ≤ b₀ :=
    (div_le_iff₀ hd').mpr (by rw [mul_comm];exact (div_le_iff₀ hb₀).mp (le_max_right _ _))
  refine ⟨C,κ/d,hC,hlo,?_⟩
  have hξ : 22 ≤ max 0 (historyExponent m+22) :=
    (le_add_of_nonneg_left (historyExponent_nonneg m)).trans (le_max_right _ _)
  filter_upwards [h,hw,beam_charges16 W φ m B K n hγ hc hC hξ hk hκ hm hθ hu,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (1/β),
    hj₁,hmark hθ hu, base_arc16 (hsc J) (inputPower_pos hθ 0) (show 0 < heatConst+1
      by linarith only [heat_const_nonneg]),eventually_ge_atTop (2*Real.pi/β)]
    with A he hw hcost hA hb hv hmark' hbase hπ
  intro s x h l hl t ht hy hface hx hf
  have hlog := hface
  obtain ⟨E,hE,hp,hp'⟩ := he h hl hlog hx hf
  obtain ⟨F,hF,hμ,hz⟩ := hw h hl ht hy hface hx hf
  have hβ : 1 ≤ β*A := by rw [mul_comm];exact (div_le_iff₀ q.beta).mp hb
  obtain ⟨hu₀,_,hu₂,_⟩ := h.mark_scale hl ht hy hface hβ
  have hc' : 0 ≤ frozenExponent q m.H K := by
    rw [frozenExponent_eq]
    linarith only [mul_nonneg (allGain_nn m K) q.setup.loss.pos.le,historyExponent_nonneg m]
  have hv₀ := s.valid hx
  obtain ⟨G,hG,hg,hg'⟩ := hbase h hl ht hy hv₀ (hv _ (s.at_length x) hv₀) hf
  have hs₀ : Alarm.Thermal.Slender t := by
    refine ⟨by linarith only [hu₀],?_⟩
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (by positivity)) ?_
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    have hb' := (div_le_iff₀ q.beta).mp hπ
    linarith only [hb',Real.add_one_le_exp (β*A)]
  refine ⟨(E ∪ F) ∪ G,(hE.union hF).union hG,?_,?_⟩
  · let z := plateDepth (frozenExponent q m.H K)
    have h' : (ν₀).real G ≤ Real.exp (-(5*z.val)*A) := hg.trans (Real.exp_le_exp.mpr
      (by linarith only [mul_nonneg (Spatial.Deep.depth_pos z).le s.pos.le]))
    refine (measureReal_union_le _ _).trans ((add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hp hμ)) h').trans ?_)
    have hl : 5 ≤ Real.exp (4*A) := by linarith only [hA,Real.add_one_le_exp (4*A)]
    have he : 256*(frozenExponent q m.H K+12) ≤ z.val := le_max_right _ _
    change 3*Real.exp (-(5*z.val)*A) + Real.exp (-(5*z.val)*A) + Real.exp (-(5*z.val)*A) ≤ _
    rw [show (3:ℝ)*Real.exp (-(5*z.val)*A)+Real.exp (-(5*z.val)*A)+Real.exp (-(5*z.val)*A) =
      5*Real.exp (-(5*z.val)*A) by ring]
    refine (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [s.pos,mul_le_mul_of_nonneg_right he s.pos.le,mul_nonneg hc' s.pos.le]
  have hh : MeasurableSet (h.safe l) := by
    rw [← (hs h hl).2.1]
    exact h.frozenSafe_meas hl
  intro n₀ hn₀
  have hq := hcost h hl (by simp) (pulse_strength hx hA).2 n₀ hn₀
  filter_upwards [ae_restrict_mem hh,ae_restrict_of_ae hq] with z hzs hz' hnot
  have hrows := fun {κ' : ℝ} (hh : 0 < κ') (hu : κ' ≤ κ) => hz z (fun h => hnot (.inl (.inr h))) hh hu
  obtain ⟨h₁,h₂,h₃⟩ := hz' hzs (hp' z (fun h => hnot (.inl (.inl h))))
    (hrows hk le_rfl).1 hd (Real.exp_pos _) hu₀ hu₂ ((h.first_radius16 hB ht).trans (mul_le_mul_of_nonneg_right hd₀ (Real.exp_pos _).le))
  exact ⟨h₁,h₂,h₃ _,hmark' h hl ht hs₀ hd₁ z (hg' z (fun he => hnot (.inr he)))⟩


end Room
end Gauge
end Critical.Shield.Method.Vary

