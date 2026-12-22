import PaperAlignment.EarlierFaceMotion

/-! Switch estimate on both choices of the block cut. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceRowsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Alarm.OffBall.Source
variable {K₀ H τ c : ℝ} {a v : ℕ}

theorem face_switch_rows (hk : k < endIndex) (hi₁ : k ≤ i) (hi₂ : i ≤ k+1) (hi₀ : i ≤ endIndex) (hj : j < s.grid.k)
    (hl : rad k ≤ Real.exp (fz)) (hu : Real.exp (fz) < rad (k+1))
    (hreg : Regime C N θ) (hN : 800 ≤ N) (hn : q.setup.loss.K ≤ A)
    (hβ : β ≤ 1/100000000) (hK : 2 ≤ K₀) (hH : 0 ≤ H)
    (hQ : Real.exp (-A)*H ≤ d.paperMajor X H k)
    (hτ : 0 < τ) (ha : 480*((a:ℝ)+1)/τ ≤ A)
    (hv : greenRate (v+1) A ≤ 1) (hg : greenRate (a+1+(v+1)+0+1) A ≤ β)
    (hr : faceQuietRate q A c * A^6 ≤ Real.exp (-2*A))
    (hact : (h₀).Activation s.grid.k (Real.exp (-β*A)))
    (hs : ∀ {y : ℝ}, s.Shot y → (ν₀).real ((h₀).safe (s.grid.firstFace y))ᶜ ≤
      Real.exp (-256*((historyExponent m+(K₀+6)+60)*A)))
    (hac : s.Account (Real.exp (2*A))) (hh : d.Higher X 256 (A^6*H) c)
    (hp : ∀ t : ℝ, rad k ≤ Real.exp t → Real.exp t ≤ rad (k+1) → ∀ e : s.Shot t,
      d.JumpPaper e X k a H K₀ τ ∧ d.JumpRare e X k (a+1) H) (p : PT) :
    Bound ν₀ 64 (d.faceEntry hi₀ X hj p) ((A^v)⁻¹*d.paperMajor X H k) := by
  let Q := d.paperMajor X H k
  let F := (A^(v+1))⁻¹*Q
  have hQ' : 0 ≤ Q := (mul_nonneg (Real.exp_pos _).le hH).trans hQ
  have hA : 10 ≤ A := by linarith only [hN,d.fit.low]
  have hA' : 1 ≤ A := by linarith only [hA]
  have hA₀ := s.pos
  have hF : 0 ≤ F := by unfold F; positivity
  have hpay : 4*F ≤ (A^v)⁻¹*Q := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [hA] : 4 ≤ A) hF).trans_eq ?_
    unfold F
    rw [pow_succ A v,mul_inv,←mul_assoc,mul_left_comm A,mul_inv_cancel₀ hA₀.ne',mul_one]
  let b := min (Real.log (rad (k+1))) ((fz)+Real.log 2)
  have he := (Real.lt_log_iff_exp_lt (d.fit.pos hk)).mpr hu
  have hb : (fz) < b := lt_min he (lt_add_of_pos_right _ (Real.log_pos (by norm_num)))
  have ht : (fz) < s.grid.logPoint s.grid.k := (he.trans_le
    (s.scheduled d.fit d.small hk).arc.2).trans_le (s.grid.logPoint_mono (d.restart_level_open hk))
  have hs₀ : Alarm.Thermal.Slender (fz) := by
    have hu : (fz) ≤ -8 := he.le.trans ((d.radius_upper hk).trans (by linarith only [hN,d.fit.low]))
    refine ⟨Real.exp_le_one_iff.mpr (hu.trans (by norm_num)),?_⟩
    have hh : 2*Real.pi ≤ Real.exp (-(fz)) :=
      le_trans (by linarith only [hu,Real.pi_le_four]) (Real.add_one_le_exp _)
    rw [Real.exp_neg] at hh
    exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq (inv_mul_cancel₀ (Real.exp_pos _).ne')
  have hi : ind k ≤ j := s.grid.first_le ((Real.log_le_iff_le_exp (d.fit.pos hk.le)).mpr hl)
  have hm (t : ℝ) (ht' : t ∈ Ico (fz) b) :=
    hp t (hl.trans (Real.exp_le_exp.mpr ht'.1)) ((Real.le_log_iff_exp_le (d.fit.pos hk)).mp
      (ht'.2.le.trans (min_le_left _ _)))
  by_cases hd : dist p.1 p.2 ≤ A^2*(fr)/240
  · obtain ⟨S,hS,hp',he'⟩ := d.face_switch_quiet hj ht hβ
      (by linarith only [hK] : 2 ≤ K₀+6) hA hn hg hact hs p.1
    have hprev (l : ℕ) (hl : l < i) : ind l ≤ j :=
      (d.level_le hk.le (show l ≤ k from Nat.le_of_lt_succ (hl.trans_le hi₂)) hreg).trans hi
    have hc := d.face_current_high X hi₀ hj hprev hs₀ p hd hac hh hS.compl he'
    have h₁ : faceQuietRate q A c * (A^6*H) ≤ F := by
      rw [←mul_assoc]
      refine (mul_le_mul_of_nonneg_right hr hH).trans ?_
      rw [show -2*A = -A + -A by ring,Real.exp_add,mul_assoc]
      exact mul_le_mul (face_power_price _ hA' hv) hQ (by positivity) (by positivity)
    have h₂ : Bound ν₀ 64 (S.indicator (d.faceEntry hi₀ X hj p)) (F+F) := by
      refine d.face_indicator X hi₀ hj ht hb hS (by decide) ?_
      intro t ht' e
      have hh' := ((hm t ht' e).2 hi₁ hi₂ hi₀ p).2 (v+1) 0
        ({0} : Finset ℕ) (fun _ => S) (by simp) (fun _ _ => ⟨hS,hp'⟩)
      simpa using hh'
    have h₃ := h₂.add ((hc.limit (by decide : 64 ≤ 256)).mono h₁) (by decide)
    have hu' : (fun z => S.indicator (d.faceEntry hi₀ X hj p) z +
        Sᶜ.indicator (d.faceEntry hi₀ X hj p) z) = d.faceEntry hi₀ X hj p := by
      funext z
      by_cases hz : z ∈ S <;> simp [hz]
    rw [hu'] at h₃
    exact h₃.mono ((by linarith only [hF] : F+F+F ≤ 4*F).trans hpay)
  have h₂ : Bound ν₀ 128 (Set.univ.indicator (d.faceEntry hi₀ X hj p)) (2*F+2*F) := by
    refine d.face_indicator X hi₀ hj ht hb MeasurableSet.univ (by decide) ?_
    intro t ht' e
    have hh' := ((hm t ht' e).1 hi₁ hi₂ hi₀ p (A^2/480) (by positivity)).1
    have h₁ : Real.exp t ≤ (fr)*2 := by
      have hf : Real.exp (fz) = (fr) := by
        rw [Mesh.logPoint,min_eq_left hj,Real.exp_log (Real.sqrt_pos.mpr (s.grid.pos _))]
      have h : Real.exp t ≤ Real.exp ((fz)+Real.log 2) := Real.exp_le_exp.mpr (ht'.2.le.trans (min_le_right _ _))
      rwa [Real.exp_add,hf,Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    have h₂ := (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ A^2/480)).trans
      ((by ring : A^2/480*((fr)*2) = A^2*(fr)/240).le.trans (not_le.mp hd).le)
    rw [Set.indicator_univ]
    exact (hh' h₂).mono (face_far_cost hA' hK hH hQ hτ ha hv)
  rw [Set.indicator_univ] at h₂
  exact (h₂.limit (by decide : 64 ≤ 128)).mono
    ((by ring : 2*F+2*F = 4*F).le.trans hpay)



end Board
end Gauge
end Critical.Shield.Method.Vary
end