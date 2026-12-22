import Critical.TransitArcRooms
import Critical.AnnulusHeatEvent
import Critical.AnnulusPrepared
import PaperAlignment.EarlierFaceConstruct
import PaperAlignment.EarlierBriefCoupledPoint

/-! A common earlier boundary with raw-noise locality for the old coefficient integrals. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierBriefCoupledConstructUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory

theorem earlier_brief_coupled_trial (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, 0 < B → ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ {δ : ℝ} (hd : 0 < δ) (g : BriefFullRule q hd), δ ≤ 1/100 → ∃ (L : ℝ) (g₁ : EarlierDrift), 1 ≤ L ∧ ∀ R J : ℝ, ∃ n r : ℕ, ∀ M K₂ θ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n) + 2
      ∀ a : ℕ, 0 < a →
        ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {w : Input}
        (d : Board s w N θ M), Regime C N θ →
        d.good ⊆ d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
        withinCap (s.sample w.2.1) P (R*(s.sample w.2.1).i.variance) (s.sample w.2.1).r.k →
        ∃ (D : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
        Bound ν₀ a Y (bareCost q A (f*2+4) ((f*2+4)*r)) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        ∃ e : s.Shot y,
          let cut := (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0
          (Real.exp y ≤ cut → d.BriefBare e hd D n Y) ∧
        (cut ≤ Real.exp y → ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
          let X := Tangent.Match.trial a₁ b₁ w.2.1.2.1 x
          let U := trialInput w.2.1.2.1 (⌊A⌋₊:ℝ) x
          ∃ E F : (ℕ → Ω) → ℝ,
          Bound ν₀ a E (Real.exp (-K₂*A)*U) ∧ (∀ (x : UnitTorus) (V : ℝ), Bound (twins W (testing V x)) a
            (fun z => 3*F z.1+F z.2) (Real.exp (-K₂*A)*U)) ∧
          BriefCutPoint D g hk d e X Z n E ∧ BriefCoupledPoint D g g₁ L hk d e X Z n E F) := by
  filter_upwards [earlier_simultaneous W φ hβ hH] with B he
  intro hB q m hm hh hδ δ hd g hd'
  obtain ⟨L,g₁,hL,hraw⟩ := Room.brief_drift_inputs hd hd' W φ m B hm.profiles
  obtain ⟨T,hT⟩ := eventually_atTop.1 hraw
  refine ⟨L,g₁,hL,?_⟩
  intro R J
  obtain ⟨n,r,hc⟩ := he q m hm hh hδ R J
  refine ⟨n,r,?_⟩
  intro M K₂ θ Z hZ f
  obtain ⟨g₀,hg⟩ := hc M K₂ θ Z hZ
  intro a ha
  have hg' := brief_cut_order (by omega : 2*a ≠ 0) W φ m B M K₂ θ Z n hZ hd (hd'.trans (by norm_num)) g.single
  filter_upwards [hg a ha,hg',eventually_ge_atTop (10:ℝ),eventually_ge_atTop (1/δ+1),
    brief_point_changes hd W φ m B,brief_dual_order (by omega : 2*a ≠ 0) W φ m B M (K₂+1) θ Z n hZ g₁,
    eventually_ge_atTop T,
    reserve_even ha W φ m B hh] with N h₁ h₂ h₃ hdA hf h₅ ht₀' h₄ A C s w d hr hs₀ hw hx hcap
  have hw' : A/2 ≤ -w.1 := (half_le_self s.pos.le).trans_eq hw.symm
  have hv : ‖w.2.1.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hres : d.ThermalReserve (2*a) := h₄ d hw' hv
  obtain ⟨D,Y,hD,hp,hY,hy⟩ := h₁ d hr hw hx hcap
  refine ⟨D,Y,hD,hp,hY,?_⟩
  intro k hk y hl hu
  obtain ⟨e,hs,ht⟩ := hy hk y hl hu
  have hu₀ : (d.point e).S ≤ 1 := by
    rw [d.point_time]
    apply pow_le_one₀ (Real.exp_pos _).le
    exact hu.trans ((Real.log_nonpos_iff (d.fit.pos hk).le).mp
      ((d.radius_upper hk).trans (by linarith only [s.pos])))
  refine ⟨e,fun h => brief_bare hd (hd'.trans (by norm_num)) hu₀ (hs h),?_⟩
  intro hs' a₁ b₁ ha₁ hb₁ x X U
  have hw₀ : w ∈ Plate β (J/2) A := by
    change A ≤ -w.1 ∧ -w.1 ≤ (⌊A⌋₊:ℝ)+1 ∧ Trajectory.Body.Safe β (2*(J/2)) (-w.1) w.2.1
    rw [hw,show 2*(J/2) = J by ring]
    exact ⟨le_rfl,(Nat.lt_floor_add_one A).le,hx⟩
  have ha₀ := s.pos
  have hp₀ := Real.pi_pos.trans_le hx.strength.1
  have hg₀ := pos_of_mul_pos_left hp₀ (Real.sqrt_nonneg _)
  have hc₀ : w.2.1.2.1 * Real.sqrt A ≤ 8 :=
    hx.strength.2.trans (by linarith only [Real.pi_le_four])
  have hq₀ := pow_le_pow_left₀ hp₀.le hc₀ 2
  rw [mul_pow,Real.sq_sqrt ha₀.le] at hq₀
  have hq : w.2.1.2.1^2 * N ≤ 64 :=
    (mul_le_mul_of_nonneg_left d.fit.low (sq_nonneg _)).trans (by linarith only [hq₀])
  have hn₁ : (1:ℝ) ≤ ⌊A⌋₊ := by linarith only [s.large,Nat.lt_floor_add_one A]
  have hX := d.trial_budget_floor hw₀ hr hg₀ hq ha₁ hb₁ hn₁ (Nat.floor_le s.pos.le) x
  obtain ⟨t,V,hV,he⟩ := ht hs' X
  obtain ⟨E,hE,hE'⟩ := h₂ d hk hr hres hl hu hs' X hX e t.slender
  obtain ⟨F,hF,hF'⟩ := h₅ d hk hr hres hl hu hs' X hX e t.slender
  have hp := brief_cut_point t E g (hdA.trans d.fit.low) hr (h₃.trans d.fit.low) hZ hl hu hs₀ he
    (hf d hk hr hw' hl hu e X) hE'
  refine ⟨E,F,hE.limit (by omega : a ≤ 2*a),brief_twin_order ha.ne' W (h₃.trans d.fit.low) (hF.limit (by omega : a ≤ 2*a)),hp,brief_coupled_point t hd' (hdA.trans d.fit.low) hr
    (h₃.trans d.fit.low) hZ hl hu hp hF' hL ?_⟩
  have hy : y ≤ -β*A := by
    refine ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu).trans ((d.radius_upper hk).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]
  have hj : s.grid.firstFace y < s.grid.k := by
    by_contra! hle
    have hu := s.grid.logPoint_mono hle
    rw [show s.grid.logPoint s.grid.k = -β*A from final_radius (s.sample 0)] at hu
    exact (not_le_of_gt (MarkSite.ofShot hB e hy).before) hu
  intro center R₁ U₁ hR₁ hU₁
  exact hT A (ht₀'.trans d.fit.low) d.room.self_of_nhds hj e.arc t.slender (x:=center) hR₁ hU₁


open Alarm.Selection

/-- The gap exponent is independent of the block, trial and length.
    The same positive heat ratio is used at the input, the output and all restarts. -/
theorem T_earlier_coupled_transport (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup),
      ∀ {δ : ℝ} (hd : 0 < δ), δ ≤ 1/100 → ∃ (g : BriefFullRule q hd) (L : ℝ) (g₁ : EarlierDrift), 1 ≤ L ∧
      ∀ {R J : ℝ}, 0 < R → 0 < J → ∃ n r : ℕ,
      ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 → ∀ {M : ℝ}, 0 < M → ∀ K₂ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n) + 2
      Z < (largePower θ (chosenPower Z) (2*n):ℝ) ∧
      ∀ a : ℕ, 0 < a →
        ∀ᶠ A in atTop, ∃ s : Gauge W φ m B A,
          ∀ {x₀ : State}, Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          d.good = d.room.self_of_nhds.safe (level s N θ (Tangent.Radii.count N A θ)) ∧
          ∃ (D : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
          Bound ν₀ a Y (bareCost q A (f*2+4) ((f*2+4)*r)) ∧
          ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          ∃ e : s.Shot y,
            let cut := (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0
            (Real.exp y ≤ cut → d.BriefBare e hd D n Y) ∧
          (cut ≤ Real.exp y → ∀ {a₁ b₁ : ℝ}, |a₁| ≤ A → |b₁| ≤ A → ∀ x : TangentV,
            let X := Tangent.Match.trial a₁ b₁ x₀.2.1 x
            let U := trialInput x₀.2.1 (⌊A⌋₊:ℝ) x
            ∃ E F : (ℕ → Ω) → ℝ,
            Bound ν₀ a E (Real.exp (-K₂*A)*U) ∧ (∀ (x : UnitTorus) (V : ℝ), Bound (twins W (testing V x)) a
            (fun z => 3*F z.1+F z.2) (Real.exp (-K₂*A)*U)) ∧
          BriefCutPoint D g hk d e X Z n E ∧ BriefCoupledPoint D g g₁ L hk d e X Z n E F) := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  filter_upwards [Alarm.Selection.parameters
    (by norm_num : (0:ℝ) < 1/100) (by norm_num) (by norm_num : (0:ℝ) < 1/20000)
    (by norm_num)] with β p
  filter_upwards [Gauge.exists_large (β:=β) W φ,earlier_brief_coupled_trial W φ p.tiny hH,
    eventually_gt_atTop (0:ℝ)] with B hg hp hb
  obtain ⟨l⟩ := Alarm.Direct.exists_list
  obtain ⟨i,hc,_⟩ := (Trajectory.Chart.calibrated_heat φ W p hT le_rfl hb l).exists
  let q := p.heatSeed φ W B
  let m := p.heatCandidate φ W B l i
  have hh : 103 < m.H := by unfold m; rw [hc.score]; norm_num
  have hδ : q.δ ≤ β := hc.gap.le
  obtain ⟨family⟩ := hc.family
  have hM := hg q m hc.step
  refine ⟨q,m,?_⟩
  intro δ hd hd'
  obtain ⟨g⟩ := brief_full_rule q hd hd'
  obtain ⟨L,g₁,hL,hg₁⟩ := hp hb q m family hh hδ hd g hd'
  refine ⟨g,L,g₁,hL,?_⟩
  intro R J hR hJ
  obtain ⟨n,r,he⟩ := hg₁ (11*R) (2*J)
  refine ⟨n,r,?_⟩
  intro θ hθ hθ' M hM' K₂ Z hZ f
  refine ⟨large_exponent _ _ _,?_⟩
  intro a ha
  have hβ : β ≤ 1/100000000 := p.tiny
  have ht₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  obtain ⟨N₀,h₀'⟩ := eventually_atTop.1 ((he M K₂ θ Z hZ a ha).and ((Tangent.Radii.fits hθ ht₁).and
    ((Tangent.Radii.prepared hθ hM').and (Tangent.Radii.regime (le_refl 0) hθ hθ'))))
  filter_upwards [hM,Gauge.rooms_of_safe W φ m B (2*J) hM (by positivity),
    eventually_ge_atTop (N₀+1),eventually_ge_atTop (2:ℝ)] with A hg hr h₁ h₂
  obtain ⟨s⟩ := hg
  refine ⟨s,?_⟩
  intro x₀ hx hrun N
  have hn : N₀ ≤ N := by unfold N;linarith only [h₁,Nat.lt_floor_add_one A]
  have hw : ∀ᶠ u in 𝓝 (-A,x₀,(0:State)), s.Room u := hr s
    (by change A ≤ - -A;rw [neg_neg]) (by change - -A ≤ (⌊A⌋₊:ℝ)+1;rw [neg_neg];exact (Nat.lt_floor_add_one A).le)
    (by change Trajectory.Body.Safe β (2*J) (- -A) x₀; rwa [neg_neg])
  obtain ⟨he,hf,hgrid,hreg⟩ := h₀' N hn
  have fit := hf (Nat.floor_le (by linarith only [h₂] : 0 ≤ A))
    (by linarith only [h₂,Nat.lt_floor_add_one A])
  have hm : MeasurableSet (Set.univ : Set (ℕ → Ω)) := MeasurableSet.univ
  let d := Board.create fit hβ hw (hgrid fit) hm
  have hdg := create_good_of_monotone fit hβ hw (hgrid fit) hm
    (fun _ hi => d.level_le le_rfl hi hreg)
  have hs := hdg.trans (Set.inter_univ _)
  exact ⟨d,hs,he d hreg hs.subset (by change - -A = A;rw [neg_neg]) hx
    (earlier_board_cap hR hrun)⟩

#print axioms T_earlier_coupled_transport


end Board
end Gauge
end Critical.Shield.Method.Vary
end