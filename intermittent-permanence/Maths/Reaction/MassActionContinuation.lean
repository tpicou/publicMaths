import Maths.Reaction.MeasurableExistence

namespace Maths.Reaction

open Set Filter MeasureTheory Metric Function intervalIntegral
open scoped BigOperators Topology NNReal

/-- On a half-open interval, local absolute continuity and an a.e. bounded
velocity give one Lipschitz bound all the way to the missing endpoint. -/
theorem lipschitzOn_Ico_of_ae_bounded_deriv {d : ℕ}
    {x v : ℝ → Fin d → ℝ} {a b : ℝ} (L : ℝ≥0)
    (hac : ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, s ≤ t →
      AbsolutelyContinuousOnInterval x s t)
    (hode : ∀ᵐ t, t ∈ Ico a b → HasDerivAt x (v t) t)
    (hbound : ∀ᵐ t, t ∈ Ico a b → ‖v t‖ ≤ L) :
    LipschitzOnWith L x (Ico a b) := by
  have hord (s : ℝ) (hs : s ∈ Ico a b) (t : ℝ) (ht : t ∈ Ico a b) (hst : s ≤ t) :
      dist (x t) (x s) ≤ (L : ℝ)*(t-s) := by
    apply (dist_pi_le_iff (mul_nonneg L.coe_nonneg (sub_nonneg.mpr hst))).mpr
    intro i
    let P : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hiac : AbsolutelyContinuousOnInterval (fun r => x r i) s t :=
      P.lipschitzWith.comp_absolutelyContinuousOnInterval (hac s hs t ht hst)
    have hd : ∀ᵐ r, r ∈ uIoc s t → ‖deriv (fun q => x q i) r‖ ≤ L := by
      filter_upwards [hode, hbound] with r hr hb hmem
      have hstI : r ∈ Icc s t := by
        simpa [uIcc_of_le hst] using uIoc_subset_uIcc hmem
      have hI : r ∈ Ico a b := ⟨hs.1.trans hstI.1, hstI.2.trans_lt ht.2⟩
      have hdi : HasDerivAt (fun q => x q i) (v r i) r :=
        P.hasFDerivAt.comp_hasDerivAt r (hr hI)
      rw [hdi.deriv]
      exact (norm_le_pi_norm (v r) i).trans (hb hI)
    calc
      dist (x t i) (x s i) = ‖x t i-x s i‖ := dist_eq_norm _ _
      _ = ‖∫ r in s..t, deriv (fun q => x q i) r‖ := by
        rw [hiac.integral_deriv_eq_sub]
      _ ≤ (L : ℝ)*|t-s| := norm_integral_le_of_norm_le_const_ae hd
      _ = (L : ℝ)*(t-s) := by rw [abs_of_nonneg (sub_nonneg.mpr hst)]
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rcases le_total s t with hst | hts
  · simpa [dist_comm (x s), Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)] using
      hord s hs t ht hst
  · simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] using hord t ht s hs hts

/-- Bounded mass-action trajectories have a finite-time endpoint even for
merely measurable rates. The extension is Lipschitz and preserves the state
bound at the endpoint. No continuation theorem is assumed. -/
theorem massAction_bounded_endpoint {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) {k : ℝ → Fin m → ℝ}
    {x : ℝ → Fin d → ℝ} {T : ℝ} (hT : 0 < T) (B R : ℝ≥0)
    (hk : ∀ᵐ t, t ∈ Ico 0 T → ‖k t‖ ≤ B)
    (hx : ∀ t ∈ Ico 0 T, ‖x t‖ ≤ R)
    (hac : ∀ a b, 0 ≤ a → a ≤ b → b < T → AbsolutelyContinuousOnInterval x a b)
    (hode : ∀ᵐ t, t ∈ Ico 0 T → HasDerivAt x (massAction source target (k t) (x t)) t) :
    ∃ (z : ℝ → Fin d → ℝ) (L : ℝ≥0), LipschitzWith L z ∧
      EqOn x z (Ico 0 T) ∧ ‖z T‖ ≤ R := by
  let S : ℝ := max (B : ℝ) (R : ℝ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) S).exists_bound_of_continuousOn
    (contDiff_massAction_joint source target).continuous.continuousOn
  let L : ℝ≥0 := ⟨max 0 C, le_max_left _ _⟩
  have hb : ∀ᵐ t, t ∈ Ico 0 T → ‖massAction source target (k t) (x t)‖ ≤ L := by
    filter_upwards [hk] with t ht hmem
    have hp : (k t,x t) ∈ closedBall (0 : (Fin m → ℝ) × (Fin d → ℝ)) S := by
      simp only [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      exact ⟨(ht hmem).trans (le_max_left _ _), (hx t hmem).trans (le_max_right _ _)⟩
    exact (hC (k t,x t) hp).trans (le_max_right _ _)
  have hlip := lipschitzOn_Ico_of_ae_bounded_deriv L
    (fun a ha b hb hab => hac a b ha.1 hab hb.2) hode hb
  obtain ⟨z, hz, heq⟩ := hlip.extend_pi
  refine ⟨z, L, hz, heq, ?_⟩
  have hsub : Ico 0 T ⊆ {t | ‖z t‖ ≤ (R : ℝ)} := by
    intro t ht
    change ‖z t‖ ≤ R
    rw [← heq ht]
    exact hx t ht
  have hc := closure_minimal hsub (isClosed_le hz.continuous.norm continuous_const)
  rw [closure_Ico (ne_of_lt hT)] at hc
  exact hc ⟨hT.le, le_rfl⟩

/-- A convenient Lipschitz splice. Clamping the two time arguments joins
the curves exactly at their common endpoint, without assuming AC gluing. -/
theorem lipschitz_splice {d : ℕ} {z w : ℝ → Fin d → ℝ} {A B : ℝ≥0}
    (hz : LipschitzWith A z) (hw : LipschitzWith B w) (T : ℝ) :
    LipschitzWith (A+B) (fun t => z (min t T)+w (max t T)-z T) := by
  have hmin : LipschitzWith 1 (fun t : ℝ => min t T) := LipschitzWith.id.min_const T
  have hmax : LipschitzWith 1 (fun t : ℝ => max t T) := LipschitzWith.id.max_const T
  have h₁ : LipschitzWith A (fun t => z (min t T)) := by
    simpa [Function.comp_def] using hz.comp hmin
  have h₂ : LipschitzWith B (fun t => w (max t T)) := by
    simpa [Function.comp_def] using hw.comp hmax
  simpa [sub_eq_add_neg] using (h₁.add h₂).add (LipschitzWith.const (-z T))

/-- Continuation through any finite time at which an existing nonlinear
trajectory remains bounded. Rates are measurable and bounded on forward
time. The extension agrees with the entire old trajectory before T. -/
theorem massAction_continue_of_bounded {d m : ℕ}
    (source target : Fin m → Fin d → ℕ) (B R : ℝ≥0) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (k : ℝ → Fin m → ℝ),
      AEStronglyMeasurable k volume →
      (∀ᵐ t, 0 ≤ t → ‖k t‖ ≤ B) →
      ∀ (T : ℝ), 0 < T → ∀ x : ℝ → Fin d → ℝ,
      (∀ t ∈ Ico 0 T, ‖x t‖ ≤ R) →
      (∀ a b, 0 ≤ a → a ≤ b → b < T → AbsolutelyContinuousOnInterval x a b) →
      (∀ᵐ t, t ∈ Ico 0 T → HasDerivAt x (massAction source target (k t) (x t)) t) →
      ∃ u : ℝ → Fin d → ℝ, EqOn u x (Ico 0 T) ∧
        AbsolutelyContinuousOnInterval u 0 (T+τ) ∧
        (∀ᵐ t, t ∈ Icc 0 (T+τ) →
          HasDerivAt u (massAction source target (k t) (u t)) t) := by
  obtain ⟨τ, hτ, L, hex⟩ := massAction_uniform_local_existence source target B R
  refine ⟨τ, hτ, ?_⟩
  intro k hk hkb T hT x hx hac hode
  obtain ⟨z, A, hz, hxz, hzT⟩ := massAction_bounded_endpoint source target hT B R
    (by filter_upwards [hkb] with t ht hmem; exact ht hmem.1) hx hac hode
  obtain ⟨y, hyT, hylip, _, _, hyode⟩ := hex T k hk
    (by filter_upwards [hkb] with t ht hmem; exact ht (hT.le.trans hmem.1)) (z T) hzT
  obtain ⟨w, hw, hyw⟩ := hylip.extend_pi
  have hwT : w T = z T := (hyw ⟨le_rfl, by linarith⟩).symm.trans hyT
  let u : ℝ → Fin d → ℝ := fun t => z (min t T)+w (max t T)-z T
  have hul : ∀ t, t ≤ T → u t = z t := by
    intro t ht
    simp [u, min_eq_left ht, max_eq_right ht, hwT]
  have hur : ∀ t, T ≤ t → u t = w t := by
    intro t ht
    simp [u, min_eq_right ht, max_eq_left ht, add_sub_cancel_left]
  have hux : EqOn u x (Ico 0 T) := fun t ht => (hul t ht.2.le).trans (hxz ht).symm
  have huy : EqOn u y (Icc T (T+τ)) := fun t ht => (hur t ht.1).trans (hyw ht).symm
  have huLip : LipschitzWith (A+L) u := lipschitz_splice hz hw T
  refine ⟨u, hux, huLip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [hode, hyode, volume.ae_ne 0, volume.ae_ne T, volume.ae_ne (T+τ)]
    with t hdx hdy ht0 htT htend hmem
  rcases lt_or_gt_of_ne htT with hleft | hright
  · have h0 : 0 < t := lt_of_le_of_ne hmem.1 (Ne.symm ht0)
    have he : u =ᶠ[𝓝 t] x := by
      filter_upwards [Ioo_mem_nhds h0 hleft] with s hs
      exact hux ⟨hs.1.le, hs.2⟩
    rw [hux ⟨h0.le, hleft⟩]
    exact (hdx ⟨h0.le, hleft⟩).congr_of_eventuallyEq he
  · have hend : t < T+τ := lt_of_le_of_ne hmem.2 htend
    have he : u =ᶠ[𝓝 t] y := by
      filter_upwards [Ioo_mem_nhds hright hend] with s hs
      exact huy ⟨hs.1.le, hs.2.le⟩
    rw [huy ⟨hright.le, hend.le⟩]
    exact (hdy ⟨hright.le, hend.le⟩).congr_of_eventuallyEq he

end Maths.Reaction
