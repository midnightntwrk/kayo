# KORE Verification Controls Index

This directory contains **2766** standalone KORE verification controls (`<id>.kore`, `start.kore`, `end.toml`, and Stage-1 `kore-k*.toml` sidecars), grouped below by the semantic family of their primary cited ruling in [`../texts/`](../texts/).
Each control is independently checked by `kayo kore coherence semantics/kore`, `kayo check semantics/kore/FLOW.toml`, and `kore-in-lean/tools/scorecard.py --suite flow`.

## Overview by Semantic Family

| Family | Controls |
|---|---:|
| [`attributes`](#attributes) | 999 |
| [`collections`](#collections) | 156 |
| [`connectives`](#connectives) | 219 |
| [`equations`](#equations) | 215 |
| [`float`](#float) | 112 |
| [`frontend`](#frontend) | 13 |
| [`integers`](#integers) | 49 |
| [`kequal`](#kequal) | 32 |
| [`other`](#other) | 148 |
| [`priority`](#priority) | 127 |
| [`sorts`](#sorts) | 165 |
| [`steps`](#steps) | 350 |
| [`strings`](#strings) | 69 |
| [`tokens`](#tokens) | 21 |
| [`validity`](#validity) | 91 |

## Overview by Primary End Kind

| Primary End Kind | Controls |
|---|---:|
| `finals` | 1491 |
| `open` | 896 |
| `nomodel` | 278 |
| `refused` | 31 |
| `undetermined` | 31 |
| `unsupported` | 25 |
| `unwritable` | 14 |

## attributes

_999 controls._

<details>
<summary>Show all 999 `attributes` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c100-kerr-t100-no-unit`](c100-kerr-t100-no-unit/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c1000-float-transcendental-at-zero`](c1000-float-transcendental-at-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1001-float-integral-max-min-root`](c1001-float-integral-max-min-root/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1002-float-pow-rem-rat2float`](c1002-float-pow-rem-rat2float/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1005-float-float2int-nan`](c1005-float-float2int-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10050-t31-div-zero-both-sides-none-size-applied`](c10050-t31-div-zero-both-sides-none-size-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10051-t201-bitrange-negative-both-sides-none-size-applied`](c10051-t201-bitrange-negative-both-sides-none-size-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10052-t201-sext-zero-length-both-sides-none-size-applied`](c10052-t201-sext-zero-length-both-sides-none-size-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10053-int-spelling-sentence-at-read-cap-size-applied`](c10053-int-spelling-sentence-at-read-cap-size-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10054-t90-float-spellings-sentence-size-applied`](c10054-t90-float-spellings-sentence-size-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1006-string-float2string-string2float`](c1006-string-float2string-string2float/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1007-string-floatformat-binary`](c1007-string-floatformat-binary/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c101-kerr-t35-left-out`](c101-kerr-t35-left-out/end.toml) | `finals` | [`kk:t398-hooked-algebraic-attribute`](../texts/t398-hooked-algebraic-attribute/entry.toml) | 1 |
| [`c10100-t34-list-size-repeated-item-applied`](c10100-t34-list-size-repeated-item-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10153-t90-nan-spelling-sort-variable`](c10153-t90-nan-spelling-sort-variable/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10201-anywhere-forall-same-head-no-one-way`](c10201-anywhere-forall-same-head-no-one-way/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c1025-minthost-t498-compare-bitwise`](c1025-minthost-t498-compare-bitwise/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c103-kerr-t100-parametric`](c103-kerr-t100-parametric/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c10300-nojunk-inj-unwritten-two-generators`](c10300-nojunk-inj-unwritten-two-generators/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c10304-nojunk-split-beside-mint-schema`](c10304-nojunk-split-beside-mint-schema/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c104-kerr-unit-undeclared`](c104-kerr-unit-undeclared/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c10403-anywhere-left-and-top-implies-same-head`](c10403-anywhere-left-and-top-implies-same-head/end.toml) | `finals` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 |
| [`c10510-listhole-nojunk-set-constants-decide`](c10510-listhole-nojunk-set-constants-decide/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c10511-listhole-nojunk-set-inj-decides`](c10511-listhole-nojunk-set-inj-decides/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10533-held-app-start-comm-swap`](c10533-held-app-start-comm-swap/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c106-kerr-t100-b-swapped`](c106-kerr-t100-b-swapped/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c10650-t193-list-unit-both-sides-kept-applied`](c10650-t193-list-unit-both-sides-kept-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10660-t193-add-held-dv-pinned-kept-applied`](c10660-t193-add-held-dv-pinned-kept-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10661-t34-list-size-repeated-item-under-int-applied`](c10661-t34-list-size-repeated-item-under-int-applied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c107-kerr-t100-a-parametric`](c107-kerr-t100-a-parametric/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c10700-owedfix-anywhere-merged-beside-nojunk`](c10700-owedfix-anywhere-merged-beside-nojunk/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c10701-owedfix-anywhere-implies-top-only`](c10701-owedfix-anywhere-implies-top-only/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c10705-owedfix-anywhere-implies-top-closure-off`](c10705-owedfix-anywhere-implies-top-closure-off/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c10707-owedfix-closure-congruence-beside-nojunk`](c10707-owedfix-closure-congruence-beside-nojunk/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c10750-top-axiom-beside-split`](c10750-top-axiom-beside-split/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c108-kerr-unit-undeclared-step`](c108-kerr-unit-undeclared-step/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c10800-unwritable-range-held-element-after-step`](c10800-unwritable-range-held-element-after-step/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c10801-mul-zero-held-start`](c10801-mul-zero-held-start/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10802-mul-zero-held-after-step`](c10802-mul-zero-held-after-step/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c10803-held-dv-sibling-function-named`](c10803-held-dv-sibling-function-named/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10804-held-dv-sibling-alias-named`](c10804-held-dv-sibling-alias-named/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10806-held-dv-sibling-rule-at-head`](c10806-held-dv-sibling-rule-at-head/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c10807-held-dv-sibling-constant-argument`](c10807-held-dv-sibling-constant-argument/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c10831-t806-held-dv-key-premise`](c10831-t806-held-dv-key-premise/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10833-t716-held-dv-key-choice-apart`](c10833-t716-held-dv-key-choice-apart/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10855-conjread-ctor-part-decides-left`](c10855-conjread-ctor-part-decides-left/end.toml) | `open` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 + default |
| [`c10858-conjread-anywhere-same-head-second-conjunct`](c10858-conjread-anywhere-same-head-second-conjunct/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c10876-lhs-function-constant-against-constructor`](c10876-lhs-function-constant-against-constructor/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c10883-function-constructor-symbol-against-constructor`](c10883-function-constructor-symbol-against-constructor/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c10890-set-constants-split-beside-nojunk`](c10890-set-constants-split-beside-nojunk/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10893-closure-congruence-beside-kept-nojunk`](c10893-closure-congruence-beside-kept-nojunk/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c10910-comm-function-head-no-sibling`](c10910-comm-function-head-no-sibling/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c10911-comm-function-head-owise-held`](c10911-comm-function-head-owise-held/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c10912-law-variant-lower-number`](c10912-law-variant-lower-number/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c10913-law-variant-nested-lower-number`](c10913-law-variant-nested-lower-number/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c10914-law-variant-premise-binding`](c10914-law-variant-premise-binding/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c10915-rule-left-comm-head`](c10915-rule-left-comm-head/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c10916-comm-function-head-two-values`](c10916-comm-function-head-two-values/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c10917-rule-left-plain-head-written-order`](c10917-rule-left-plain-head-written-order/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c10940-t405-int-eq-one-element-reflexive`](c10940-t405-int-eq-one-element-reflexive/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10941-t405-unit-hook-beside-foreign-make-empty`](c10941-t405-unit-hook-beside-foreign-make-empty/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10942-t405-unit-hook-beside-foreign-ctor-facts`](c10942-t405-unit-hook-beside-foreign-ctor-facts/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10945-k224f-twohook-backslash-lookup-oneway-collapse`](c10945-k224f-twohook-backslash-lookup-oneway-collapse/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10946-t405-sort-hook-beside-foreign-map-hooks`](c10946-t405-sort-hook-beside-foreign-map-hooks/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c10966-retryprem-ctor-left-loose-binding`](c10966-retryprem-ctor-left-loose-binding/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c10971-retryprem-premise-term-not-one-element`](c10971-retryprem-premise-term-not-one-element/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c10974-retryprem-premise-term-may-be-empty`](c10974-retryprem-premise-term-may-be-empty/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c1100-minthost-t499-wrap-shift-not`](c1100-minthost-t499-wrap-shift-not/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1101-minthost-t561-pow`](c1101-minthost-t561-pow/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1102-minthost-t560-smin`](c1102-minthost-t560-smin/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1103-minthost-t560-umax`](c1103-minthost-t560-umax/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1104-minthost-t560-umin`](c1104-minthost-t560-umin/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c112-judge-t100-a-alias`](c112-judge-t100-a-alias/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c1130-kdcollq2-t451-lists-value-order`](c1130-kdcollq2-t451-lists-value-order/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c1132-kdcollq2b-t451-keys-list-two-keys`](c1132-kdcollq2b-t451-keys-list-two-keys/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1133-kdcollq2b-t451-values-apart`](c1133-kdcollq2b-t451-values-apart/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c114-kdefaults-t493-injective-value`](c114-kdefaults-t493-injective-value/end.toml) | `finals/open` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 2 + default |
| [`c11460-attr-form-comm-payload`](c11460-attr-form-comm-payload/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c11461-attr-form-comm-sort-parameter`](c11461-attr-form-comm-sort-parameter/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c11462-attr-form-idem-payload`](c11462-attr-form-idem-payload/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c11463-attr-form-injection-payload-beside`](c11463-attr-form-injection-payload-beside/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c11464-attr-form-constructor-payload`](c11464-attr-form-constructor-payload/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11467-attr-form-constructor-payload-kept`](c11467-attr-form-constructor-payload-kept/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c115-kdefaults-t464-total-ceil`](c115-kdefaults-t464-total-ceil/end.toml) | `finals` | [`kk:t464-total-attribute-alone`](../texts/t464-total-attribute-alone/entry.toml) | 2 |
| [`c116-kdefaults-t493-one-way-unstated`](c116-kdefaults-t493-one-way-unstated/end.toml) | `finals/open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 2 + default |
| [`c11600-split-order-lesser-number-first`](c11600-split-order-lesser-number-first/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c11601-split-order-lesser-number-last`](c11601-split-order-lesser-number-last/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c11602-split-order-three-numbers-ascending`](c11602-split-order-three-numbers-ascending/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c11603-split-order-three-numbers-descending`](c11603-split-order-three-numbers-descending/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c11604-split-order-equal-keys-x-first`](c11604-split-order-equal-keys-x-first/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c11605-split-order-equal-keys-y-first`](c11605-split-order-equal-keys-y-first/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c11700-premise-in-element-first-top`](c11700-premise-in-element-first-top/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c11704-premise-in-element-first-exists`](c11704-premise-in-element-first-exists/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c11710-premise-in-variables-loose-first`](c11710-premise-in-variables-loose-first/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11720-premise-loose-then-one-way-rename-a`](c11720-premise-loose-then-one-way-rename-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11730-premise-collection-frame-below-loose`](c11730-premise-collection-frame-below-loose/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11733-premise-collection-frame-below-one-way`](c11733-premise-collection-frame-below-one-way/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11736-premise-rederive-nested-splits-a`](c11736-premise-rederive-nested-splits-a/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11740-premise-derived-from-replaced-a`](c11740-premise-derived-from-replaced-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11741-premise-derived-from-replaced-b`](c11741-premise-derived-from-replaced-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11742-premise-derived-from-unmarked-a`](c11742-premise-derived-from-unmarked-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11743-premise-derived-from-unmarked-b`](c11743-premise-derived-from-unmarked-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11744-premise-derived-from-equals-fixed-a`](c11744-premise-derived-from-equals-fixed-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11745-premise-derived-from-equals-fixed-b`](c11745-premise-derived-from-equals-fixed-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11746-premise-rederive-split-a`](c11746-premise-rederive-split-a/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11748-premise-seed-nested-binder-exists`](c11748-premise-seed-nested-binder-exists/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11749-premise-seed-nested-binder-not-exists`](c11749-premise-seed-nested-binder-not-exists/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11751-hook-one-value-variable-first`](c11751-hook-one-value-variable-first/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c11756-premise-seed-free-unbound-a`](c11756-premise-seed-free-unbound-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11757-premise-seed-free-unbound-b`](c11757-premise-seed-free-unbound-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11758-premise-rederive-split-four-a`](c11758-premise-rederive-split-four-a/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11759-premise-rederive-split-four-b`](c11759-premise-rederive-split-four-b/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11760-premise-rederive-split-three-loose-map-a`](c11760-premise-rederive-split-three-loose-map-a/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11761-premise-rederive-split-three-loose-map-b`](c11761-premise-rederive-split-three-loose-map-b/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11762-premise-rederive-split-chain-a`](c11762-premise-rederive-split-chain-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11763-premise-rederive-split-chain-b`](c11763-premise-rederive-split-chain-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11764-premise-rederive-loose-chain-a`](c11764-premise-rederive-loose-chain-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11765-premise-rederive-loose-chain-b`](c11765-premise-rederive-loose-chain-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11766-premise-rederive-split-disjunct-a`](c11766-premise-rederive-split-disjunct-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11767-premise-rederive-split-disjunct-b`](c11767-premise-rederive-split-disjunct-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11768-premise-rederive-nested-disjunct-a`](c11768-premise-rederive-nested-disjunct-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11769-premise-rederive-nested-disjunct-b`](c11769-premise-rederive-nested-disjunct-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11772-premise-loose-held-nested-four-a`](c11772-premise-loose-held-nested-four-a/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11773-premise-loose-held-nested-four-b`](c11773-premise-loose-held-nested-four-b/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11774-premise-loose-held-split-five-a`](c11774-premise-loose-held-split-five-a/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11775-premise-loose-held-split-five-b`](c11775-premise-loose-held-split-five-b/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c11776-premise-rederive-nested-binder-a`](c11776-premise-rederive-nested-binder-a/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11777-premise-rederive-nested-binder-b`](c11777-premise-rederive-nested-binder-b/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c11780-ctor-premise-variable-second`](c11780-ctor-premise-variable-second/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c11783-bound-binding-variable-second`](c11783-bound-binding-variable-second/end.toml) | `open` | [`kk:t464-total-attribute-alone`](../texts/t464-total-attribute-alone/entry.toml) | 1 + default |
| [`c11786-anywhere-premise-variable-second`](c11786-anywhere-premise-variable-second/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c11789-anywhere-identity-plain-variable-first`](c11789-anywhere-identity-plain-variable-first/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c11792-anywhere-identity-plain-variable-second`](c11792-anywhere-identity-plain-variable-second/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c11815-anywhere-key-bound-side-second`](c11815-anywhere-key-bound-side-second/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c11816-anywhere-identity-bound-side-second`](c11816-anywhere-identity-bound-side-second/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c11819-unused-constants-two-hundred`](c11819-unused-constants-two-hundred/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c11820-unused-constants-four-hundred`](c11820-unused-constants-four-hundred/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c11900-t454-plain-bitwidth-two-suffix`](c11900-t454-plain-bitwidth-two-suffix/end.toml) | `unsupported` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c1202-kdparam-t296-sext-instance-unnamed`](c1202-kdparam-t296-sext-instance-unnamed/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c1221-ksplitgate3-t423-unread-sort-bears`](c1221-ksplitgate3-t423-unread-sort-bears/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c1222-ksplitgate4-t423-unread-bears-through-read`](c1222-ksplitgate4-t423-unread-bears-through-read/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c12301-split-three-renamed-left-sides`](c12301-split-three-renamed-left-sides/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c12404-attr-form-domain-values-payload`](c12404-attr-form-domain-values-payload/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12408-attr-form-anywhere-payload`](c12408-attr-form-anywhere-payload/end.toml) | `finals` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 |
| [`c12426-attr-form-unit-twin-dropped`](c12426-attr-form-unit-twin-dropped/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12427-attr-form-unit-payload`](c12427-attr-form-unit-payload/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12428-attr-form-unit-sort-parameter`](c12428-attr-form-unit-sort-parameter/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12461-float-exact-sum-below-power-of-two`](c12461-float-exact-sum-below-power-of-two/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12463-float-int-conversion-below-power-of-two`](c12463-float-int-conversion-below-power-of-two/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12464-float-round-datum-below-power-of-two`](c12464-float-round-datum-below-power-of-two/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12465-float-rational-tie-past-two-to-fifty-three`](c12465-float-rational-tie-past-two-to-fifty-three/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12466-float-rational-nearest-of-long-pair`](c12466-float-rational-nearest-of-long-pair/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12467-float-remainder-quotient-past-fifty-three-bits`](c12467-float-remainder-quotient-past-fifty-three-bits/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12468-float-remainder-negative-past-fifty-three-bits`](c12468-float-remainder-negative-past-fifty-three-bits/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12469-float-root-fifth-of-two-to-twenty`](c12469-float-root-fifth-of-two-to-twenty/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12470-float-exp-near-midpoint`](c12470-float-exp-near-midpoint/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c12473-float-atan-near-midpoint`](c12473-float-atan-near-midpoint/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c12474-float-exp-beyond-transcendental-box`](c12474-float-exp-beyond-transcendental-box/end.toml) | `unsupported` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c125-kdefaults-t396-unit-one-way`](c125-kdefaults-t396-unit-one-way/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12500-list-make-held-element-pattern`](c12500-list-make-held-element-pattern/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12507-range-element-apart-from-unit`](c12507-range-element-apart-from-unit/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12510-list-unit-writers-several-hooks-least-name`](c12510-list-unit-writers-several-hooks-least-name/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12511-list-concat-held-other-operand-none`](c12511-list-concat-held-other-operand-none/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c126-kdefaults-t397-functional-value`](c126-kdefaults-t397-functional-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c12607-alias-doubling-eighteen`](c12607-alias-doubling-eighteen/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c12608-alias-doubling-four`](c12608-alias-doubling-four/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c12609-alias-two-families-eighteen`](c12609-alias-two-families-eighteen/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c1262-str2tok-t527-token2string-hooked-ticket`](c1262-str2tok-t527-token2string-hooked-ticket/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12700-onevalue-written-once`](c12700-onevalue-written-once/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c12750-unused-declarations-json-rest-dropped`](c12750-unused-declarations-json-rest-dropped/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c12751-unused-declarations-member-written-free-acyclic`](c12751-unused-declarations-member-written-free-acyclic/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12800-hook-form-keyword-no-hook-total`](c12800-hook-form-keyword-no-hook-total/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12801-hook-form-keyword-hook-payload-total`](c12801-hook-form-keyword-hook-payload-total/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12802-hook-form-sort-no-argument-dv`](c12802-hook-form-sort-no-argument-dv/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c12805-hook-form-ctor-hook-payload`](c12805-hook-form-ctor-hook-payload/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12811-hook-form-sort-exact-beside-no-argument`](c12811-hook-form-sort-exact-beside-no-argument/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12813-hook-form-escaped-name`](c12813-hook-form-escaped-name/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12814-hook-form-exact-alone`](c12814-hook-form-exact-alone/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12816-hook-form-plain-fn-equation`](c12816-hook-form-plain-fn-equation/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12818-hook-form-plain-total-fn`](c12818-hook-form-plain-total-fn/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12819-hook-form-partial-fn-equation-payload`](c12819-hook-form-partial-fn-equation-payload/end.toml) | `finals` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c12820-hook-form-partial-fn-equation-twin`](c12820-hook-form-partial-fn-equation-twin/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12821-hook-form-setvar-symbol-hook-payload`](c12821-hook-form-setvar-symbol-hook-payload/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c12822-hook-keyword-partial-fn-equation`](c12822-hook-keyword-partial-fn-equation/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12823-hook-keyword-partial-fn-equation-twin`](c12823-hook-keyword-partial-fn-equation-twin/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12824-hook-keyword-ctor`](c12824-hook-keyword-ctor/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12825-hook-keyword-ctor-twin`](c12825-hook-keyword-ctor-twin/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12826-hook-keyword-fn-in-lhs`](c12826-hook-keyword-fn-in-lhs/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1283-iteinst-kequal-equations-at-instance`](c1283-iteinst-kequal-equations-at-instance/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12830-hook-form-cyc-sort-payload`](c12830-hook-form-cyc-sort-payload/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12831-hook-form-cyc-sort-twin`](c12831-hook-form-cyc-sort-twin/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12840-chain-34-ground-rules`](c12840-chain-34-ground-rules/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12841-chain-100-ground-rules-late-start`](c12841-chain-100-ground-rules-late-start/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12862-tie-constructor-attribute-apart-names-t396`](c12862-tie-constructor-attribute-apart-names-t396/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c12863-equality-constructor-attribute-apart-names-t396`](c12863-equality-constructor-attribute-apart-names-t396/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c1288-hook-in-premise-only`](c1288-hook-in-premise-only/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12900-macro-form-payload-root-class`](c12900-macro-form-payload-root-class/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c12901-alias-rec-form-sort-parameter-root-class`](c12901-alias-rec-form-sort-parameter-root-class/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c12908-cycle-function-constructor-no-generator`](c12908-cycle-function-constructor-no-generator/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12909-sibling-function-constructor-no-junk-unstated-conditioned`](c12909-sibling-function-constructor-no-junk-unstated-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c12912-macro-root-class-member`](c12912-macro-root-class-member/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c12913-alias-root-class-member`](c12913-alias-root-class-member/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c12914-macro-form-payload-one-value`](c12914-macro-form-payload-one-value/end.toml) | `open` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 + default |
| [`c12937-bytes-foreign-order-constant-marked`](c12937-bytes-foreign-order-constant-marked/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c12938-bytes-foreign-order-constant-unmarked`](c12938-bytes-foreign-order-constant-unmarked/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c12962-t234-held-dv-key-ceil-premise`](c12962-t234-held-dv-key-ceil-premise/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12963-t423-drop-mark-ceil-premise`](c12963-t423-drop-mark-ceil-premise/end.toml) | `unsupported` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12964-t30-marked-not-ceil-premise`](c12964-t30-marked-not-ceil-premise/end.toml) | `unsupported` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c12971-kore-lean-malformed-hasdomainvalues-no-base`](c12971-kore-lean-malformed-hasdomainvalues-no-base/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c12972-kore-lean-mint-census-unrelated-drop-alias`](c12972-kore-lean-mint-census-unrelated-drop-alias/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c1303-depart-t470-string2float-off-syntax`](c1303-depart-t470-string2float-off-syntax/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1304-depart-t475-string2json-invalid`](c1304-depart-t475-string2json-invalid/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1305-depart-t534-replace-large-count`](c1305-depart-t534-replace-large-count/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1306-depart-t785-replace-overlapping`](c1306-depart-t785-replace-overlapping/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1307-strslice-t713-ord-above-255`](c1307-strslice-t713-ord-above-255/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c131-kd400-t397-functional-unselected`](c131-kd400-t397-functional-unselected/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c1310-float-rat2float-tie`](c1310-float-rat2float-tie/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1311-float-rat2float-overflow`](c1311-float-rat2float-overflow/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c1320-sort-json-conversions`](c1320-sort-json-conversions/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1321-json-string-conversions`](c1321-json-string-conversions/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1334-float-host-min-round-exact`](c1334-float-host-min-round-exact/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1339-worseev-t493-equated-and-form`](c1339-worseev-t493-equated-and-form/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c134-kd400-t464-total-unselected`](c134-kd400-t464-total-unselected/end.toml) | `open` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 + default |
| [`c1343-t100-unit-shape-one-law-sorted`](c1343-t100-unit-shape-one-law-sorted/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c1344-t465-total-functional-uninspected`](c1344-t465-total-functional-uninspected/end.toml) | `finals` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c14-t14-silent`](c14-t14-silent/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c1401-rangebuf-rangemap-lookup-find-range`](c1401-rangebuf-rangemap-lookup-find-range/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1450-kdgaps2-t801-injective-function`](c1450-kdgaps2-t801-injective-function/end.toml) | `open` | [`kk:t801-injective-function-symbol`](../texts/t801-injective-function-symbol/entry.toml) | 1 + default |
| [`c15-simplification-claim`](c15-simplification-claim/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c1530-jsonk-t475-json2string-unnamed`](c1530-jsonk-t475-json2string-unnamed/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1560-float-floor-infinity`](c1560-float-floor-infinity/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c1561-float-integral-zero-result`](c1561-float-integral-zero-result/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1562-float-max-min-zero`](c1562-float-max-min-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c1563-float-max-min-two-formats`](c1563-float-max-min-two-formats/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1565-float-pow-negative-base`](c1565-float-pow-negative-base/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1567-float-rat2float-negative-denominator`](c1567-float-rat2float-negative-denominator/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1568-float-rem-host-unevaluated`](c1568-float-rem-host-unevaluated/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1569-float-rat2float-host-unevaluated`](c1569-float-rat2float-host-unevaluated/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1580-mintwidth-instance-values`](c1580-mintwidth-instance-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1581-mintwidth-instance-two-params`](c1581-mintwidth-instance-two-params/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1585-mintwidth-t800-name-agrees`](c1585-mintwidth-t800-name-agrees/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c1586-mintwidth-t800-nat-agrees`](c1586-mintwidth-t800-nat-agrees/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c1587-mintwidth-t800-no-marks`](c1587-mintwidth-t800-no-marks/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c1615-kdt493ctl-t491-idx-anywhere`](c1615-kdt493ctl-t491-idx-anywhere/end.toml) | `open` | [`kk:t491-anywhere-production-value`](../texts/t491-anywhere-production-value/entry.toml) | 1 + default |
| [`c1617-hookeqc-t34-list-order-eqs`](c1617-hookeqc-t34-list-order-eqs/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1618-hookeqc-t34-set-order-eqs`](c1618-hookeqc-t34-set-order-eqs/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1620-hookeqc2-t34-map-order-eqs`](c1620-hookeqc2-t34-map-order-eqs/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1623-hookeqc2-t34-list-values-apart`](c1623-hookeqc2-t34-list-values-apart/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1640-widthname-lengthmint-name`](c1640-widthname-lengthmint-name/end.toml) | `open` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 + default |
| [`c1641-widthname-lengthmint-instance`](c1641-widthname-lengthmint-instance/end.toml) | `open` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 + default |
| [`c1642-widthname-lengthmint-band`](c1642-widthname-lengthmint-band/end.toml) | `open` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 + default |
| [`c1660-kdt493new-injective-equated`](c1660-kdt493new-injective-equated/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c170-nomodel-t396-unit-ctor`](c170-nomodel-t396-unit-ctor/end.toml) | `open` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 + default |
| [`c171-nomodel-t396-unit-near-miss`](c171-nomodel-t396-unit-near-miss/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c172-nomodel-t409-pair`](c172-nomodel-t409-pair/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c173-nomodel-unit-c-unvalued`](c173-nomodel-unit-c-unvalued/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c1750-kdt396-t493-premise-equated`](c1750-kdt396-t493-premise-equated/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c1751-kdt396-t493-and-equated`](c1751-kdt396-t493-and-equated/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c1753-kdt396-t396-function-side`](c1753-kdt396-t396-function-side/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c1754-kdt396-t493-forall-equated`](c1754-kdt396-t493-forall-equated/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c1755-kdt396-t801-function-unit`](c1755-kdt396-t801-function-unit/end.toml) | `open` | [`kk:t801-injective-function-symbol`](../texts/t801-injective-function-symbol/entry.toml) | 1 + default |
| [`c1766-kdfollowb-t143-abs-nan`](c1766-kdfollowb-t143-abs-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c1780-rangebuf-t790-kywd-renamed`](c1780-rangebuf-t790-kywd-renamed/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c1781-jsonk-t790-kywd-renamed`](c1781-jsonk-t790-kywd-renamed/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c1786-kdfollowd-t143-neg-nan-compare`](c1786-kdfollowd-t143-neg-nan-compare/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c1787-kdrmguard-t469-rangemap-step`](c1787-kdrmguard-t469-rangemap-step/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c1820-s2f-t470-string2float-values`](c1820-s2f-t470-string2float-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c183-endinorder-fixed-point`](c183-endinorder-fixed-point/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c184-endinorder-nested-fixed-point`](c184-endinorder-nested-fixed-point/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1841-hookeqb-t193-bool-eq-true`](c1841-hookeqb-t193-bool-eq-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1890-condreq-unnamed-literal`](c1890-condreq-unnamed-literal/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c1900-kdcoll-t38-elem-beside-frame`](c1900-kdcoll-t38-elem-beside-frame/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1901-kdcoll-t38-empty-frame`](c1901-kdcoll-t38-empty-frame/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1902-kdcoll-t38-no-frame-size`](c1902-kdcoll-t38-no-frame-size/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1903-kdcoll-t39-cell-elem-frame`](c1903-kdcoll-t39-cell-elem-frame/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1904-kdlistpat-t38-list-head-beside-frame`](c1904-kdlistpat-t38-list-head-beside-frame/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1905-kdlistpat-t38-list-tail-beside-frame`](c1905-kdlistpat-t38-list-tail-beside-frame/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1906-kdlistpat-t38-list-empty-frame`](c1906-kdlistpat-t38-list-empty-frame/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1907-kdlistpat-t38-list-no-frame-same-length`](c1907-kdlistpat-t38-list-no-frame-same-length/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1909-kdlistpat-t38-list-two-frames`](c1909-kdlistpat-t38-list-two-frames/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1910-kdlistpat-t38-list-frame-between`](c1910-kdlistpat-t38-list-frame-between/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1936-cut-returns`](c1936-cut-returns/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c1960-boolprec-float-value-format-apart`](c1960-boolprec-float-value-format-apart/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1980-kdcollset-t38-repeated-key-value`](c1980-kdcollset-t38-repeated-key-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1981-kdcollset-t38-set-elem-beside-frame`](c1981-kdcollset-t38-set-elem-beside-frame/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1982-kdcollset-t38-set-empty-frame`](c1982-kdcollset-t38-set-empty-frame/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1983-kdcollset-t38-set-two-frames`](c1983-kdcollset-t38-set-two-frames/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1984-kdcollset2-t38-set-item-once`](c1984-kdcollset2-t38-set-item-once/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1991-kdfloatcanon-t90-range-fraction`](c1991-kdfloatcanon-t90-range-fraction/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1992-kdfloatcanon-t90-range-cancel-sign`](c1992-kdfloatcanon-t90-range-cancel-sign/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1994-kdrankbool-hook-eq-ranked`](c1994-kdrankbool-hook-eq-ranked/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c1995-kdrankbool-hook-eq-ranked-equality`](c1995-kdrankbool-hook-eq-ranked-equality/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c200-strslice-string-values`](c200-strslice-string-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c201-strslice-t174-chr-no-value`](c201-strslice-t174-chr-no-value/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c2011-kdnomutstruct-t801-function-one-way`](c2011-kdnomutstruct-t801-function-one-way/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c202-strslice-t174-ord-no-value`](c202-strslice-t174-ord-no-value/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c2031-kdb2scase-t466-base2string-radix-below`](c2031-kdb2scase-t466-base2string-radix-below/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c2032-kdb2scase-t466-base2string-radix-negative`](c2032-kdb2scase-t466-base2string-radix-negative/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c204-strslice-t170-substr-reversed`](c204-strslice-t170-substr-reversed/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c2056-collhide-t38-cell-ground-pattern-value`](c2056-collhide-t38-cell-ground-pattern-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2057-collhide2-t34-library-ground-lhs-value`](c2057-collhide2-t34-library-ground-lhs-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c206-strslice-t172-find-past`](c206-strslice-t172-find-past/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2067-kreadctor6-t12-premise-ticket-decides`](c2067-kreadctor6-t12-premise-ticket-decides/end.toml) | `open` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 + default |
| [`c2085-g11-bytes-dv-read`](c2085-g11-bytes-dv-read/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c209-strslice-escapes`](c209-strslice-escapes/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2090-nonground-t710-occurs`](c2090-nonground-t710-occurs/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c2091-nonground-t711-occurs-inj`](c2091-nonground-t711-occurs-inj/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c2096-kdt469apart-t469-no-attribute`](c2096-kdt469apart-t469-no-attribute/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2100-c36trace-t405-cell-map-element-one-value`](c2100-c36trace-t405-cell-map-element-one-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2101-c36trace-t405-cell-map-unit-one-value`](c2101-c36trace-t405-cell-map-unit-one-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2102-c36trace-t405-cell-set-element-one-value`](c2102-c36trace-t405-cell-set-element-one-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2103-c36trace-t405-cell-map-add-instance`](c2103-c36trace-t405-cell-map-add-instance/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2131-choicekeys-t716-bound-key-open`](c2131-choicekeys-t716-bound-key-open/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c2132-choicekeys-t716-same-keys-two-maps`](c2132-choicekeys-t716-same-keys-two-maps/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c2134-choicekeys-t716-one-map-two-writings`](c2134-choicekeys-t716-one-map-two-writings/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c2154-minthost-urem`](c2154-minthost-urem/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2155-unitctor-t396-kompiled-unit-step`](c2155-unitctor-t396-kompiled-unit-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c2160-hookpins-int-sub-compare`](c2160-hookpins-int-sub-compare/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2161-hookpins-bool-and-eq`](c2161-hookpins-bool-and-eq/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2162-hookpins-t33-string-compare`](c2162-hookpins-t33-string-compare/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2163-hookpins-t713-chr-substr-find`](c2163-hookpins-t713-chr-substr-find/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2185-finite-carrier-ctor-nomodel`](c2185-finite-carrier-ctor-nomodel/end.toml) | `nomodel` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2190-fincount-three-nullary-nomodel`](c2190-fincount-three-nullary-nomodel/end.toml) | `nomodel` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2191-fincount-two-nullary-value`](c2191-fincount-two-nullary-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2192-fincount-equated-pair-value`](c2192-fincount-equated-pair-value/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c2194-fincount-no-base-nomodel`](c2194-fincount-no-base-nomodel/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2198-finfollow-no-base-plain-sort`](c2198-finfollow-no-base-plain-sort/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c2199-finfollow-base-plain-sort`](c2199-finfollow-base-plain-sort/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c2202-fnargs-bare-beside`](c2202-fnargs-bare-beside/end.toml) | `finals` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c2206-worseev-t12-default-nomodel-beside-ticket`](c2206-worseev-t12-default-nomodel-beside-ticket/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c2251-finfollow-apart-cycle-bool`](c2251-finfollow-apart-cycle-bool/end.toml) | `nomodel` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2309-libhook-t405-foreign-total-unnamed`](c2309-libhook-t405-foreign-total-unnamed/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c231-collslice-cell-set-order`](c231-collslice-cell-set-order/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c232-collslice-cell-map-order`](c232-collslice-cell-map-order/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2346-close3-t90-floatformat-nan`](c2346-close3-t90-floatformat-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c240-collslice-function-value`](c240-collslice-function-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c241-collslice-function-value-order`](c241-collslice-function-value-order/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c242-collslice-list-values`](c242-collslice-list-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2422-oneticket-hook-in-premise-unread`](c2422-oneticket-hook-in-premise-unread/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c245-collslice-list-index-lit`](c245-collslice-list-index-lit/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c246-collslice-list-index-arg`](c246-collslice-list-index-arg/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c247-collslice-list-get-front`](c247-collslice-list-get-front/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c25-t14-uninspected`](c25-t14-uninspected/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c2507-kdsmall2-unwritable-set-difference`](c2507-kdsmall2-unwritable-set-difference/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2508-kdsmall2-t794-unit-by-hook`](c2508-kdsmall2-t794-unit-by-hook/end.toml) | `finals` | [`kk:t794-collection-sort-keys`](../texts/t794-collection-sort-keys/entry.toml) | 1 |
| [`c2518-floatzero-t814-zero-beside-number`](c2518-floatzero-t814-zero-beside-number/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c2519-floatzero-t814-one-zero-twice`](c2519-floatzero-t814-one-zero-twice/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c261-strslice-search-values`](c261-strslice-search-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c262-strslice-replace-values`](c262-strslice-replace-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2638-minthost-t562-round-wide`](c2638-minthost-t562-round-wide/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c265-strslice-set-decoded-order`](c265-strslice-set-decoded-order/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c266-h1-int-decoded-backslash`](c266-h1-int-decoded-backslash/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c267-strslice-t172-findchar-past`](c267-strslice-t172-findchar-past/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c268-strslice-findchar-neg`](c268-strslice-findchar-neg/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c273-strslice-replacefirst-empty-needle`](c273-strslice-replacefirst-empty-needle/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c274-strslice-t245-rfind-length`](c274-strslice-t245-rfind-length/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c276-strslice-conv-values`](c276-strslice-conv-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c277-strslice-t466-int2string-zeros`](c277-strslice-t466-int2string-zeros/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c278-n16-map-two-frames`](c278-n16-map-two-frames/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c2793-kdsmall2-unit-undeclared-facts`](c2793-kdsmall2-unit-undeclared-facts/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c29-h0-int-add`](c29-h0-int-add/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c290-kkcollq-map-inclusion-updateall`](c290-kkcollq-map-inclusion-updateall/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c291-kkcollq-map-difference-removeall-keys`](c291-kkcollq-map-difference-removeall-keys/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c292-kkcollq-set-difference-intersection-inclusion-list2set`](c292-kkcollq-set-difference-intersection-inclusion-list2set/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c300-bytesslice-values`](c300-bytesslice-values/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c31-h0b-int-escape`](c31-h0b-int-escape/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c320-floatslice-values`](c320-floatslice-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c321-floatslice-t143-abs-zero`](c321-floatslice-t143-abs-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c322-floatslice-literal-tie`](c322-floatslice-literal-tie/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c323-floatslice-host-format`](c323-floatslice-host-format/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3235-kdmultiframe-t812-list-three-frames`](c3235-kdmultiframe-t812-list-three-frames/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3236-kdmultiframe-t812-set-two-frames-three-items`](c3236-kdmultiframe-t812-set-two-frames-three-items/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c326-floatslice-host-values`](c326-floatslice-host-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c33-h0b-int-negative`](c33-h0b-int-negative/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c34-h0b-hook-no-name`](c34-h0b-hook-no-name/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3400-t821-values-differ`](c3400-t821-values-differ/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3401-t821-zero-beside-number`](c3401-t821-zero-beside-number/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c3402-t821-one-value`](c3402-t821-one-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3403-t821-two-zeros`](c3403-t821-two-zeros/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c3420-hookeq1-t193-int-ground-true`](c3420-hookeq1-t193-int-ground-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c344-mintslice-host-values-64-256`](c344-mintslice-host-values-64-256/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3440-param1-t454-round-instance`](c3440-param1-t454-round-instance/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c345-mintslice-host-width`](c345-mintslice-host-width/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c346-mintslice-host-unevaluated-smax`](c346-mintslice-host-unevaluated-smax/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c347-mintslice-signed-division`](c347-mintslice-signed-division/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c348-mintslice-signed-neg`](c348-mintslice-signed-neg/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c3480-unnamed-neg-nan-moved`](c3480-unnamed-neg-nan-moved/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3481-unnamed-neg-nan-number-rule`](c3481-unnamed-neg-nan-number-rule/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c3482-unnamed-neg-nan-literal-rule`](c3482-unnamed-neg-nan-literal-rule/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3483-unnamed-floor-zero-number-rule`](c3483-unnamed-floor-zero-number-rule/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3484-unnamed-zero-own-zero`](c3484-unnamed-zero-own-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3485-unnamed-zero-nan-literal`](c3485-unnamed-zero-nan-literal/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3486-unnamed-total-int-literal`](c3486-unnamed-total-int-literal/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3487-unnamed-nan-other-format`](c3487-unnamed-nan-other-format/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c3488-floatnan-floor-nan`](c3488-floatnan-floor-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3489-floatnan-exponent-nan`](c3489-floatnan-exponent-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3572-condnfnarrow-nojunk-bears-through-read`](c3572-condnfnarrow-nojunk-bears-through-read/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c3581-ffifree-t405-free-arity-total-unnamed`](c3581-ffifree-t405-free-arity-total-unnamed/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3595-param2-t454-list-mint-instance`](c3595-param2-t454-list-mint-instance/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3597-param3-t456-size-mint-plain`](c3597-param3-t456-size-mint-plain/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3598-param3-t454-size-mint-instance`](c3598-param3-t454-size-mint-instance/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3630-kdhours2-t405-int-ctor-add`](c3630-kdhours2-t405-int-ctor-add/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3631-kdhours2-t296-add-one-unnamed-hook`](c3631-kdhours2-t296-add-one-unnamed-hook/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3632-kdhours2-add-two-unnamed-named`](c3632-kdhours2-add-two-unnamed-named/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c3633-kdhours2-add-two-unnamed`](c3633-kdhours2-add-two-unnamed/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3634-kdhours3-t405-int-ctor-rhs-named`](c3634-kdhours3-t405-int-ctor-rhs-named/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c3635-kdhours4-t405-int-ctor-unit-named`](c3635-kdhours4-t405-int-ctor-unit-named/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3640-hours5-t405-int-ctor-ctor-named`](c3640-hours5-t405-int-ctor-ctor-named/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3651-param5-t823-start-literal-width`](c3651-param5-t823-start-literal-width/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c3653-param6-t296-no-width-schema`](c3653-param6-t296-no-width-schema/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c3680-floatnan-floatformat-nan`](c3680-floatnan-floatformat-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c3681-floatnan-string2float-nan`](c3681-floatnan-string2float-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3700-mut2-one-value-sentence-read`](c3700-mut2-one-value-sentence-read/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c39-h1-int-add-02`](c39-h1-int-add-02/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3935-floatnan3-float2string-nan-round-trip`](c3935-floatnan3-float2string-nan-round-trip/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3942-bytes1-t180-int2bytes-negative-unnamed`](c3942-bytes1-t180-int2bytes-negative-unnamed/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c3943-bytes1-t461-string2bytes-above-unnamed`](c3943-bytes1-t461-string2bytes-above-unnamed/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3953-hookeqset-t35-set-ground-true`](c3953-hookeqset-t35-set-ground-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c3970-smalli2-t495-b2i-order-agree`](c3970-smalli2-t495-b2i-order-agree/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c3971-smalli2-t495-b2i-sign-agree`](c3971-smalli2-t495-b2i-sign-agree/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c3972-smalli2-t495-i2b-order-agree`](c3972-smalli2-t495-i2b-order-agree/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c3974-bytesend-t495-b2i-sign-part`](c3974-bytesend-t495-b2i-sign-part/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c40-h1-int-le`](c40-h1-int-le/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4042-kdside6-t05-ensures-dead`](c4042-kdside6-t05-ensures-dead/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 2 |
| [`c4054-audit5-string2int-leading-zero`](c4054-audit5-string2int-leading-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4070-t465-total-uninspected`](c4070-t465-total-uninspected/end.toml) | `finals` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c4090-floatfmtk-p20x4-below-threshold`](c4090-floatfmtk-p20x4-below-threshold/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4092-floatfmtk-p11x5-least-subnormal`](c4092-floatfmtk-p11x5-least-subnormal/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4094-floathostk-pow-left-base`](c4094-floathostk-pow-left-base/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c41-h1-bool-xor`](c41-h1-bool-xor/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4100-kdjson1-t805-repeated-names-valid`](c4100-kdjson1-t805-repeated-names-valid/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4110-chrrec-t174-chr-written-one-value`](c4110-chrrec-t174-chr-written-one-value/end.toml) | `nomodel` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c4111-chrrec-t802-chr-surrogate-written-one-value`](c4111-chrrec-t802-chr-surrogate-written-one-value/end.toml) | `nomodel` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c4132-keysorder5-fincount-exact-clique`](c4132-keysorder5-fincount-exact-clique/end.toml) | `nomodel` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4133-keysorder5-fincount-clique-text-first`](c4133-keysorder5-fincount-clique-text-first/end.toml) | `nomodel` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4140-readand-t493-equated-top-first`](c4140-readand-t493-equated-top-first/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c4141-readand-hook-eq-right-and-top`](c4141-readand-hook-eq-right-and-top/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4170-kdjsonk-t838-whitespace`](c4170-kdjsonk-t838-whitespace/end.toml) | `finals` | [`kk:t798-hookless-library-sort-recognition`](../texts/t798-hookless-library-sort-recognition/entry.toml) | 1 |
| [`c42-h1-int-and`](c42-h1-int-and/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c420-nd-choice-one`](c420-nd-choice-one/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c4225-errparam2-t833-mixed-union`](c4225-errparam2-t833-mixed-union/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c4226-errparam2-t833-variant-no-step`](c4226-errparam2-t833-variant-no-step/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c4231-condnfdecide-one-elem-not-apart-model`](c4231-condnfdecide-one-elem-not-apart-model/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c425-nd-choice-unnamed`](c425-nd-choice-unnamed/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c4261-hoursland3-t465-mint2bytes-instance-total`](c4261-hoursland3-t465-mint2bytes-instance-total/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c4266-floatround-exp-one`](c4266-floatround-exp-one/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4267-floatround-sin-one`](c4267-floatround-sin-one/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4268-floatround-cos-one`](c4268-floatround-cos-one/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4269-floatround-atan-one`](c4269-floatround-atan-one/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4280-carrierbound-count-equals-bound-model`](c4280-carrierbound-count-equals-bound-model/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c43-h1-t452-negative`](c43-h1-t452-negative/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4319-jsonk-t790-rest-dropped`](c4319-jsonk-t790-rest-dropped/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c4331-hookeq5-t34-list-size-repeated-item`](c4331-hookeq5-t34-list-size-repeated-item/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c441-param-other-symbol`](c441-param-other-symbol/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c4462-singlesb3-t465-hook-no-value-unapplied`](c4462-singlesb3-t465-hook-no-value-unapplied/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4477-unstg7-keq-two-pairs`](c4477-unstg7-keq-two-pairs/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c45-h1-int-bare-literal`](c45-h1-int-bare-literal/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4506-set-concat-equal-items-no-step`](c4506-set-concat-equal-items-no-step/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4520-critpair5-t30-absence-against-void-holds`](c4520-critpair5-t30-absence-against-void-holds/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4524-floatsup4-t537-rat2float-above-range`](c4524-floatsup4-t537-rat2float-above-range/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4525-floatsup4-t537-integral-above-range`](c4525-floatsup4-t537-integral-above-range/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4570-multisort-h2-related-nomodel`](c4570-multisort-h2-related-nomodel/end.toml) | `nomodel` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4572-multisort-list-push-value`](c4572-multisort-list-push-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c46-h2-int-div-zero`](c46-h2-int-div-zero/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c460-floatslice-suffix-no-x`](c460-floatslice-suffix-no-x/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4600-hookkept-prelude-lemmas`](c4600-hookkept-prelude-lemmas/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4601-hookkept-collection-axioms`](c4601-hookkept-collection-axioms/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4602-hookkept-c05-hooks-one-rule`](c4602-hookkept-c05-hooks-one-rule/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4605-hookkept-t564-push-lemma`](c4605-hookkept-t564-push-lemma/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4606-hookkept-t503-union-lemma`](c4606-hookkept-t503-union-lemma/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4607-hookkept-t201-bitrange-lemmas`](c4607-hookkept-t201-bitrange-lemmas/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4608-hookkept-t31-ediv-min-lemmas`](c4608-hookkept-t31-ediv-min-lemmas/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4609-hookkept-t32-ne-lemmas`](c4609-hookkept-t32-ne-lemmas/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c461-floatslice-suffix-x-first`](c461-floatslice-suffix-x-first/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c462-floatslice-empty-body`](c462-floatslice-empty-body/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c463-floatslice-empty-exponent`](c463-floatslice-empty-exponent/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c464-floatslice-suffix-empty-exponent-width`](c464-floatslice-suffix-empty-exponent-width/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4640-floatsup5-r2f-threshold-sign`](c4640-floatsup5-r2f-threshold-sign/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4642-floatsup5-t146-rem-tie`](c4642-floatsup5-t146-rem-tie/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c465-floatslice-exponent-first`](c465-floatslice-exponent-first/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c466-floatslice-point-alone`](c466-floatslice-point-alone/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4670-hookreada-t564-push-ground-true`](c4670-hookreada-t564-push-ground-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4671-hookreada-t503-union-ground-true`](c4671-hookreada-t503-union-ground-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4680-hookreadb-t201-bitrange-ground-true`](c4680-hookreadb-t201-bitrange-ground-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4681-hookreadb-t201-sext-ground-true`](c4681-hookreadb-t201-sext-ground-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4686-keqread-t193-kne-ground-true`](c4686-keqread-t193-kne-ground-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4687-keqread2-wholetext-keq-ground-kept`](c4687-keqread2-wholetext-keq-ground-kept/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c47-h2-int-div-negative`](c47-h2-int-div-negative/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c48-h2-int-shr-negative`](c48-h2-int-shr-negative/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4860-kundech-map-inclusion-updateall`](c4860-kundech-map-inclusion-updateall/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4861-kundech-map-difference-removeall-keys`](c4861-kundech-map-difference-removeall-keys/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4862-kundech-map-lookup-update-remove-inkeys-size`](c4862-kundech-map-lookup-update-remove-inkeys-size/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4863-kundech-set-in-size`](c4863-kundech-set-in-size/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4864-kundech-set-inclusion-intersection-list2set`](c4864-kundech-set-inclusion-intersection-list2set/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4865-kundech-list-size-repeated`](c4865-kundech-list-size-repeated/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4866-kundech-bytes-concat-length-reverse-substr-update`](c4866-kundech-bytes-concat-length-reverse-substr-update/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4868-kundech-rangemap-keys-lists-find-range-unit`](c4868-kundech-rangemap-keys-lists-find-range-unit/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4882-njnest-cycle-no-joint-base`](c4882-njnest-cycle-no-joint-base/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c49-h2-int-log2-zero`](c49-h2-int-log2-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4900-covctrl-bytesowise-get-enum-index`](c4900-covctrl-bytesowise-get-enum-index/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c4910-fnmeet2-int-requires-apart-value`](c4910-fnmeet2-int-requires-apart-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4911-fnmeet2-map-unit-apart-value`](c4911-fnmeet2-map-unit-apart-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c4913-fnmeet2-kseq-append-value`](c4913-fnmeet2-kseq-append-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c4923-ovlctrl-member-written-free-acyclic`](c4923-ovlctrl-member-written-free-acyclic/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c4926-cycwrit-member-open-family-cycle-conditioned`](c4926-cycwrit-member-open-family-cycle-conditioned/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c4927-cycwrit-unmarked-member-ctor-cycle-conditioned`](c4927-cycwrit-unmarked-member-ctor-cycle-conditioned/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c4955-ovlfix3-mirror-other-member-equated-nomodel`](c4955-ovlfix3-mirror-other-member-equated-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c4956-ovlfix5-member-right-side-equated-nomodel`](c4956-ovlfix5-member-right-side-equated-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c4957-ovlfix5-member-heads-equation-closed-nomodel`](c4957-ovlfix5-member-heads-equation-closed-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c4958-ovlfix5-uncovered-member-equated-nomodel`](c4958-ovlfix5-uncovered-member-equated-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c4959-ovlfix5-covered-general-injection-apart`](c4959-ovlfix5-covered-general-injection-apart/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c4984-wholeinja2-rhs-apart-p-idem-ticket`](c4984-wholeinja2-rhs-apart-p-idem-ticket/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c4995-convlaw-assoc-ctor-apart-undecided`](c4995-convlaw-assoc-ctor-apart-undecided/end.toml) | `open` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 + default |
| [`c4996-convlaw-comm-ctor-apart-undecided`](c4996-convlaw-comm-ctor-apart-undecided/end.toml) | `open` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 + default |
| [`c4997-ovlfix6-variable-side-equated-nomodel`](c4997-ovlfix6-variable-side-equated-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c50-h2-int-bitrange-pow`](c50-h2-int-bitrange-pow/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c500-floatslice-empty-text`](c500-floatslice-empty-text/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c5000-krustport-clean-family-uncovered-start`](c5000-krustport-clean-family-uncovered-start/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5004-krustport-ctor-apart-written-comm-nomodel`](c5004-krustport-ctor-apart-written-comm-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5005-krustport-ctor-apart-written-assoc-nomodel`](c5005-krustport-ctor-apart-written-assoc-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5006-krustport-comm-attr-ctor-written-noconf-nomodel`](c5006-krustport-comm-attr-ctor-written-noconf-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c501-floatslice-signed-nan`](c501-floatslice-signed-nan/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c5010-choicenonint-t716-range-below-string`](c5010-choicenonint-t716-range-below-string/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5020-ovlfix7-closed-unclean-injection-split`](c5020-ovlfix7-closed-unclean-injection-split/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5021-ovlfix7-and-top-variable-side-nomodel`](c5021-ovlfix7-and-top-variable-side-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c504-floatslice-literal-underflow`](c504-floatslice-literal-underflow/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c5040-convlaw3-idem-written-eq-apart-nomodel`](c5040-convlaw3-idem-written-eq-apart-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5041-convlaw3-comm-written-eqs-apart-nomodel`](c5041-convlaw3-comm-written-eqs-apart-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5043-convprobe-comm-below-inj-head-eqs-nomodel`](c5043-convprobe-comm-below-inj-head-eqs-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5044-convprobe-comm-below-head-idem-nomodel`](c5044-convprobe-comm-below-head-idem-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5045-convprobe-assoc-comm-three-steps-eqs-nomodel`](c5045-convprobe-assoc-comm-three-steps-eqs-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5046-convprobe-assoc-comm-idem-three-steps-nomodel`](c5046-convprobe-assoc-comm-idem-three-steps-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5047-convprobe-assoc-attr-written-oneway-nomodel`](c5047-convprobe-assoc-attr-written-oneway-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5048-convprobe-comm-below-head-written-meet-nomodel`](c5048-convprobe-comm-below-head-written-meet-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c508-floatslice-t143-zero-result-sign`](c508-floatslice-t143-zero-result-sign/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c5090-ovlfix8-projection-left-inverse-clean`](c5090-ovlfix8-projection-left-inverse-clean/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5091-ovlfix8-projection-lookalike-function-nomodel`](c5091-ovlfix8-projection-lookalike-function-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5092-ovlfix8-projection-narrower-domain-nomodel`](c5092-ovlfix8-projection-narrower-domain-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5093-ovlfix8-projection-initkcell-use-clean`](c5093-ovlfix8-projection-initkcell-use-clean/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c510-floatslice-arith-exact`](c510-floatslice-arith-exact/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5105-probe2-no-base-mutual`](c5105-probe2-no-base-mutual/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5111-port2-log2-hook-functional-alone`](c5111-port2-log2-hook-functional-alone/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c5112-port2-equation-to-undefined-hook-functional-alone`](c5112-port2-equation-to-undefined-hook-functional-alone/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c512-floatslice-t143-neg-zero`](c512-floatslice-t143-neg-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c5120-ovlfix8-nojunk-incomplete-member-unlisted-nomodel`](c5120-ovlfix8-nojunk-incomplete-member-unlisted-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5121-ovlfix8-nojunk-complete-members-listed-apart`](c5121-ovlfix8-nojunk-complete-members-listed-apart/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5140-useaudit-function-chain-member-equated-nomodel`](c5140-useaudit-function-chain-member-equated-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5141-topside-inj-equals-top-whole-sort-nomodel`](c5141-topside-inj-equals-top-whole-sort-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5142-topside-inj-equals-exists-whole-sort-nomodel`](c5142-topside-inj-equals-exists-whole-sort-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5143-topside-inj-equals-not-bottom-whole-sort-nomodel`](c5143-topside-inj-equals-not-bottom-whole-sort-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5144-topside-function-equals-top-whole-sort-nomodel`](c5144-topside-function-equals-top-whole-sort-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5145-topside-function-equals-exists-whole-sort-nomodel`](c5145-topside-function-equals-exists-whole-sort-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5146-topsidefix2-function-equals-not-function-constant-nomodel`](c5146-topsidefix2-function-equals-not-function-constant-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5147-topsidefix2-function-equals-constructor-application-nomodel`](c5147-topsidefix2-function-equals-constructor-application-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5148-topsidefix3-function-equals-unreached-sort-application-nomodel`](c5148-topsidefix3-function-equals-unreached-sort-application-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5149-topsidefix3-function-equals-sort-variable-position-nomodel`](c5149-topsidefix3-function-equals-sort-variable-position-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5150-cycunit-right-unit-found`](c5150-cycunit-right-unit-found/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5151-cycunit-left-unit-found`](c5151-cycunit-left-unit-found/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5152-cycunit-hartsres-no-operand-sort-acyclic`](c5152-cycunit-hartsres-no-operand-sort-acyclic/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5153-cycunit-hartsres2-unit-sort-fits-no-argument-acyclic`](c5153-cycunit-hartsres2-unit-sort-fits-no-argument-acyclic/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5154-cycunit-unitcontra-written-eq-nomodel`](c5154-cycunit-unitcontra-written-eq-nomodel/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c5155-cycunit-unit-cycle-variable-operand-conditioned`](c5155-cycunit-unit-cycle-variable-operand-conditioned/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5156-cycunit-unit-cycle-written-errata-conditioned`](c5156-cycunit-unit-cycle-written-errata-conditioned/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5160-acprobe-comm-ctor-function-eq-apart-nomodel`](c5160-acprobe-comm-ctor-function-eq-apart-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5161-acprobe-comm-ctor-function-eq-attr-apart-nomodel`](c5161-acprobe-comm-ctor-function-eq-attr-apart-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5162-acprobe-comm-ctor-set-two-items-size-no-value`](c5162-acprobe-comm-ctor-set-two-items-size-no-value/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5163-acfix-comm-ctor-below-head-function-eq-nomodel`](c5163-acfix-comm-ctor-below-head-function-eq-nomodel/end.toml) | `nomodel` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5171-lawprobe-unit-lhs-function-eq-apart-nomodel`](c5171-lawprobe-unit-lhs-function-eq-apart-nomodel/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c5172-lawprobe-unit-lhs-function-eq-priority-value`](c5172-lawprobe-unit-lhs-function-eq-priority-value/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c5173-lawprobe-comm-attr-rewrite-lhs-step`](c5173-lawprobe-comm-attr-rewrite-lhs-step/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5174-lawprobe-comm-written-rewrite-lhs-step`](c5174-lawprobe-comm-written-rewrite-lhs-step/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5175-lawprobe-unit-ground-lhs-function-eq-apart-nomodel`](c5175-lawprobe-unit-ground-lhs-function-eq-apart-nomodel/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c5176-lawprobe-comm-attr-rewrite-lhs-under-wrapper-step`](c5176-lawprobe-comm-attr-rewrite-lhs-under-wrapper-step/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5177-lawprobe-comm-ctor-rewrite-lhs-under-wrapper-step`](c5177-lawprobe-comm-ctor-rewrite-lhs-under-wrapper-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5179-lawprobe2-unit-ctor-ground-lhs-function-eq-apart-nomodel`](c5179-lawprobe2-unit-ctor-ground-lhs-function-eq-apart-nomodel/end.toml) | `nomodel` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c5180-lawprobe2-comm-ctor-rewrite-lhs-step`](c5180-lawprobe2-comm-ctor-rewrite-lhs-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5181-lawprobe3-comm-ctor-nested-rewrite-lhs-under-wrapper-step`](c5181-lawprobe3-comm-ctor-nested-rewrite-lhs-under-wrapper-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5182-lawprobe3-unit-ctor-rewrite-lhs-under-wrapper-step`](c5182-lawprobe3-unit-ctor-rewrite-lhs-under-wrapper-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5184-lawprobe4-written-unit-right-side-ctor-rewrite-lhs-step`](c5184-lawprobe4-written-unit-right-side-ctor-rewrite-lhs-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5191-lawfix2-written-unit-left-side-ctor-rewrite-lhs-step`](c5191-lawfix2-written-unit-left-side-ctor-rewrite-lhs-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5193-lawprobe5-default-valued-partner-rewrite-lhs-step`](c5193-lawprobe5-default-valued-partner-rewrite-lhs-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5194-lawprobe5-premise-unit-law-rewrite-lhs-step`](c5194-lawprobe5-premise-unit-law-rewrite-lhs-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5196-lawprobe5-injective-two-unit-laws-rewrite-lhs-step`](c5196-lawprobe5-injective-two-unit-laws-rewrite-lhs-step/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c520-mintslice-host-unevaluated-round`](c520-mintslice-host-unevaluated-round/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5200-lawguard2-closure-third-head-rewrite-lhs-step`](c5200-lawguard2-closure-third-head-rewrite-lhs-step/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5201-lawguard2-two-variables-one-element-rewrite-lhs-step`](c5201-lawguard2-two-variables-one-element-rewrite-lhs-step/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5202-lawguard2-connective-side-rewrite-lhs-step`](c5202-lawguard2-connective-side-rewrite-lhs-step/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5203-lawguard2-free-variable-one-way-rewrite-lhs-step`](c5203-lawguard2-free-variable-one-way-rewrite-lhs-step/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5205-linvprem-bad-inverse-premise-member-position-nomodel`](c5205-linvprem-bad-inverse-premise-member-position-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c521-mintslice-t473-mint2bytes-host`](c521-mintslice-t473-mint2bytes-host/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5230-linvleft-function-free-value-and-top-nomodel`](c5230-linvleft-function-free-value-and-top-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5231-linvleft-function-free-value-bare-nomodel`](c5231-linvleft-function-free-value-bare-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5232-linvleft-unreached-sort-variables-one-way-nomodel`](c5232-linvleft-unreached-sort-variables-one-way-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5235-unitsub-t100-inj-shape-rewrite-lhs-ticket`](c5235-unitsub-t100-inj-shape-rewrite-lhs-ticket/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c5236-unitsub-t100-inj-shape-start-ticket`](c5236-unitsub-t100-inj-shape-start-ticket/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c5260-owiseuse-owise-sibling-member-pattern-claim-nomodel`](c5260-owiseuse-owise-sibling-member-pattern-claim-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5261-owiseuse-owise-sibling-unreached-sort-claim`](c5261-owiseuse-owise-sibling-unreached-sort-claim/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5295-reach-injective-attribute-sort-variables-nomodel`](c5295-reach-injective-attribute-sort-variables-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5296-reach-constructor-attribute-sort-variables-nomodel`](c5296-reach-constructor-attribute-sort-variables-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5297-reach-non-injective-map-value`](c5297-reach-non-injective-map-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5298-reach-membership-collapse-nomodel`](c5298-reach-membership-collapse-nomodel/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c53-h3-lhs-int-one-value`](c53-h3-lhs-int-one-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5300-meettie-in-via-d-default-apart-nomodel`](c5300-meettie-in-via-d-default-apart-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5301-meettie-in-not-apart-value`](c5301-meettie-in-not-apart-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5305-pairprobe-member-self-rule-lhs-apart-arg`](c5305-pairprobe-member-self-rule-lhs-apart-arg/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5308-pairprobe-funcalone-nojunk-one-collapse-nomodel`](c5308-pairprobe-funcalone-nojunk-one-collapse-nomodel/end.toml) | `open` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 + default |
| [`c5321-probec-cycle-anywhere-ctor-inj-conditioned`](c5321-probec-cycle-anywhere-ctor-inj-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5322-probec2-wtonto-ctor-omitted-apart-nomodel`](c5322-probec2-wtonto-ctor-omitted-apart-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5323-probec3-no-base-member-ground-value`](c5323-probec3-no-base-member-ground-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5324-probec3-no-base-family-member-ground-value`](c5324-probec3-no-base-family-member-ground-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5325-probec3-t396-nojunk-fn-apart-nomodel`](c5325-probec3-t396-nojunk-fn-apart-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5326-probec3-nojunk-diagonal-generator-nomodel`](c5326-probec3-nojunk-diagonal-generator-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5340-hooknv-t465-total-get-past-end`](c5340-hooknv-t465-total-get-past-end/end.toml) | `nomodel` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c5341-hooknv-t465-total-functional-get-past-end`](c5341-hooknv-t465-total-functional-get-past-end/end.toml) | `nomodel` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c5360-cycinj-cycle-token-sort-conditioned`](c5360-cycinj-cycle-token-sort-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5362-cycinj-cycle-one-inj-t401-acyclic`](c5362-cycinj-cycle-one-inj-t401-acyclic/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5363-cycinj-inj-target-anywhere-ctor-conditioned`](c5363-cycinj-inj-target-anywhere-ctor-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5364-cycmid-mid-sort-anywhere-ctor-conditioned`](c5364-cycmid-mid-sort-anywhere-ctor-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5365-cycmid-mid-sort-t401-acyclic`](c5365-cycmid-mid-sort-t401-acyclic/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5367-cycsib-sibling-lower-inj-anywhere-conditioned`](c5367-cycsib-sibling-lower-inj-anywhere-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5368-cycsib-sibling-lower-inj-t401-acyclic`](c5368-cycsib-sibling-lower-inj-t401-acyclic/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5369-cycsib-sibling-lower-inj-one-ctor-conditioned`](c5369-cycsib-sibling-lower-inj-one-ctor-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5370-wtonto2-ctor-omitted-equated-value`](c5370-wtonto2-ctor-omitted-equated-value/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5371-wtonto2-ctor-omitted-mixed-apart-nomodel`](c5371-wtonto2-ctor-omitted-mixed-apart-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5372-wtonto2-ctor-args-omitted-apart-nomodel`](c5372-wtonto2-ctor-args-omitted-apart-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5373-wtonto2-gen-args-ctor-omitted-apart-nomodel`](c5373-wtonto2-gen-args-ctor-omitted-apart-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5374-wtonto2-ctor-omitted-unvalued-apart-nomodel`](c5374-wtonto2-ctor-omitted-unvalued-apart-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5375-wtonto2-ctor-args-oneway-merged-nomodel`](c5375-wtonto2-ctor-args-oneway-merged-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5376-wtonto2-two-ctors-omitted-one-gen-nomodel`](c5376-wtonto2-two-ctors-omitted-one-gen-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c54-h3-lhs-int-apart`](c54-h3-lhs-int-apart/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5400-t396nj2-nojunk-fn-diseq-nomodel`](c5400-t396nj2-nojunk-fn-diseq-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5401-t396nj2-nojunk-fn-diseq-functional-nomodel`](c5401-t396nj2-nojunk-fn-diseq-functional-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5402-t396nj2-nojunk-fn-unvalued-apart-nomodel`](c5402-t396nj2-nojunk-fn-unvalued-apart-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5403-t396nj2-nojunk-bound-two-nongen-apart-nomodel`](c5403-t396nj2-nojunk-bound-two-nongen-apart-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5404-t396nj2-nojunk-two-nongen-apart-nomodel`](c5404-t396nj2-nojunk-two-nongen-apart-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5410-parprobe-no-base-param-nullary-value`](c5410-parprobe-no-base-param-nullary-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5411-parprobe-no-base-param-arg-value`](c5411-parprobe-no-base-param-arg-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5412-parprobe-no-base-family-param-arg-value`](c5412-parprobe-no-base-family-param-arg-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5413-parprobe-no-base-var-result-nomodel`](c5413-parprobe-no-base-var-result-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5414-parprobe-no-base-param-takes-sort-nomodel`](c5414-parprobe-no-base-param-takes-sort-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5415-parprobe-nojunk-sort-arg-instance-valued-nomodel`](c5415-parprobe-nojunk-sort-arg-instance-valued-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5416-parprobe-nojunk-sort-arg-instance-nomodel`](c5416-parprobe-nojunk-sort-arg-instance-nomodel/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5420-parnobase-var-result-base-value`](c5420-parnobase-var-result-base-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5421-parnobase-var-result-plain-sort-nomodel`](c5421-parnobase-var-result-plain-sort-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5422-parnobase-var-result-unfixed-value`](c5422-parnobase-var-result-unfixed-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5423-parnobase-var-result-family-nomodel`](c5423-parnobase-var-result-family-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5432-cycsib2-sibling-unmarked-members-path-member-conditioned`](c5432-cycsib2-sibling-unmarked-members-path-member-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5441-kdhooktotal2-t465-ceil-domain-total-head`](c5441-kdhooktotal2-t465-ceil-domain-total-head/end.toml) | `nomodel` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c5443-kdhooktotal2-t836-ceil-domain-hooked-total-head`](c5443-kdhooktotal2-t836-ceil-domain-hooked-total-head/end.toml) | `nomodel` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5480-kdmemgen-no-base-function-member-ground-value`](c5480-kdmemgen-no-base-function-member-ground-value/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5490-kdinjval-t836-inj-equals-apart-functional-alone`](c5490-kdinjval-t836-inj-equals-apart-functional-alone/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5491-kdinjfix-t836-inj-equals-apart-unreached`](c5491-kdinjfix-t836-inj-equals-apart-unreached/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5492-kdcycmem-function-member-ctor-cycle-conditioned`](c5492-kdcycmem-function-member-ctor-cycle-conditioned/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5493-kdcycsibmem-sibling-function-members-path-member-conditioned`](c5493-kdcycsibmem-sibling-function-members-path-member-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5494-kdcycsibmem-sibling-function-symbol-no-junk-unstated-conditioned`](c5494-kdcycsibmem-sibling-function-symbol-no-junk-unstated-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c55-h3-lhs-bool`](c55-h3-lhs-bool/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5502-kdmemprobe-sorted-sibling-members-path-member-conditioned`](c5502-kdmemprobe-sorted-sibling-members-path-member-conditioned/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5510-kdvarmem-var-result-member-base-value`](c5510-kdvarmem-var-result-member-base-value/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5513-kdvarmem-var-result-member-other-family-conditioned`](c5513-kdvarmem-var-result-member-other-family-conditioned/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5521-kdinjstep-noninjective-lhs-step-int`](c5521-kdinjstep-noninjective-lhs-step-int/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5531-kdmemprobe2-t396nb-fn-member-no-generator-nomodel`](c5531-kdmemprobe2-t396nb-fn-member-no-generator-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5532-kdmemprobe2-t396-nojunk-fn-member-apart-nomodel`](c5532-kdmemprobe2-t396-nojunk-fn-member-apart-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5541-kdmemprobe2-nojunk-var-result-ctor-unlisted-nomodel`](c5541-kdmemprobe2-nojunk-var-result-ctor-unlisted-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5542-varguard-var-result-ctor-no-nojunk-final`](c5542-varguard-var-result-ctor-no-nojunk-final/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5546-kdnbfnmem-t396nj-fn-member-arg-generator-apart-nomodel`](c5546-kdnbfnmem-t396nj-fn-member-arg-generator-apart-nomodel/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5551-eqoneway-owise-exists-below-not-one-way`](c5551-eqoneway-owise-exists-below-not-one-way/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5560-varprobe-ctor-equated-cycle-conditioned`](c5560-varprobe-ctor-equated-cycle-conditioned/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5561-varprobe-member-written-apart-cycle-conditioned`](c5561-varprobe-member-written-apart-cycle-conditioned/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5562-varprobe-unit-law-var-ctor-apart-nomodel`](c5562-varprobe-unit-law-var-ctor-apart-nomodel/end.toml) | `nomodel` | [`kk:t833-erratum-parametric-variant`](../texts/t833-erratum-parametric-variant/entry.toml) | 1 |
| [`c5570-varfix-ctor-comm-equated-cycle-conditioned`](c5570-varfix-ctor-comm-equated-cycle-conditioned/end.toml) | `open` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 + default |
| [`c5580-inj2probe-two-injections-inj-inj-under-ctor`](c5580-inj2probe-two-injections-inj-inj-under-ctor/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5581-inj2probe-one-injection-inj-inj-under-ctor`](c5581-inj2probe-one-injection-inj-inj-under-ctor/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5590-eqtwice-args-twice-below-not-one-way`](c5590-eqtwice-args-twice-below-not-one-way/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5591-eqtwice-args-twice-below-ctor`](c5591-eqtwice-args-twice-below-ctor/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c56-h3-keq-true`](c56-h3-keq-true/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c560-strslice-t182-substr-past-length`](c560-strslice-t182-substr-past-length/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c5600-rmchprobe-two-injections-choice-non-int`](c5600-rmchprobe-two-injections-choice-non-int/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c561-strslice-t183-substr-negative-start`](c561-strslice-t183-substr-negative-start/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c5621-bindrefine-req-fails-not-one-way`](c5621-bindrefine-req-fails-not-one-way/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c5624-c95tie-kseq-premise-disjoint-value`](c5624-c95tie-kseq-premise-disjoint-value/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5625-c12fnmeet-kseq-append-undef-start-value`](c5625-c12fnmeet-kseq-append-undef-start-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5644-n2gap-lengthmint-parametric`](c5644-n2gap-lengthmint-parametric/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c5666-n1b-uncomputed-format-literal-held`](c5666-n1b-uncomputed-format-literal-held/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c57-h3-keq-literals-apart`](c57-h3-keq-literals-apart/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5720-feed1-t503-union-rule-rhs`](c5720-feed1-t503-union-rule-rhs/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5721-feed1-map-entry-eq-arg`](c5721-feed1-map-entry-eq-arg/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5722-feed2-t503-union-rule-rhs-inj`](c5722-feed2-t503-union-rule-rhs-inj/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5723-feed2-map-entry-eq-arg-inj`](c5723-feed2-map-entry-eq-arg-inj/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5724-feed3-t526-int2mint-width-instance`](c5724-feed3-t526-int2mint-width-instance/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5725-feed3-t526-int2mint-residue`](c5725-feed3-t526-int2mint-residue/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5752-n1c-t801-function-one-way-inside`](c5752-n1c-t801-function-one-way-inside/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5782-p3cut5-list-commute-decides`](c5782-p3cut5-list-commute-decides/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5784-readhook-element-equal-decides`](c5784-readhook-element-equal-decides/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5787-anywhere2-t818-root-class-apart`](c5787-anywhere2-t818-root-class-apart/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c58-h3-keq-ctors-apart`](c58-h3-keq-ctors-apart/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c580-collslice-list-range-push`](c580-collslice-list-range-push/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5800-n4c5182-unit-left-ctor-rewrite-lhs-under-wrapper-step`](c5800-n4c5182-unit-left-ctor-rewrite-lhs-under-wrapper-step/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5830-errata2b-t100-unit-void-apart-kept`](c5830-errata2b-t100-unit-void-apart-kept/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c5831-errata2b-t406-comm-no-form-fn-eq`](c5831-errata2b-t406-comm-no-form-fn-eq/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c5850-boundalias2-t207-held-open-cell-set-idem`](c5850-boundalias2-t207-held-open-cell-set-idem/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c59-h3-keq-undecided`](c59-h3-keq-undecided/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5901-krules-t356-make-in-range-unwritable`](c5901-krules-t356-make-in-range-unwritable/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c5903-krules-t475-string2json-invalid-total`](c5903-krules-t475-string2json-invalid-total/end.toml) | `nomodel` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c5960-sentclass-attr-inj-bound-decides`](c5960-sentclass-attr-inj-bound-decides/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5971-latent5b-nojunk-inj-unwritten-decides`](c5971-latent5b-nojunk-inj-unwritten-decides/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c5972-latent5b-couple-parametric-bound-decides`](c5972-latent5b-couple-parametric-bound-decides/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5973-latent5b-couple-hooked-bound-decides`](c5973-latent5b-couple-hooked-bound-decides/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c5974-latent5b-hook-commuted-add-decides`](c5974-latent5b-hook-commuted-add-decides/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c60-c1-map-lookup-present`](c60-c1-map-lookup-present/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c600-intb2-hook-in-equation`](c600-intb2-hook-in-equation/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c61-c1-map-lookup-missing`](c61-c1-map-lookup-missing/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6182-latenterr-t100-unit-one-place-apart-kept`](c6182-latenterr-t100-unit-one-place-apart-kept/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c6183-latenterr-t100-name-at-two-sorts-erratum`](c6183-latenterr-t100-name-at-two-sorts-erratum/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c62-c1-map-concat-shared`](c62-c1-map-concat-shared/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c620-keqite-values`](c620-keqite-values/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c621-keqite-else-undefined`](c621-keqite-else-undefined/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c622-keqite-cond-undefined`](c622-keqite-cond-undefined/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c624-keqite-sentence-applies`](c624-keqite-sentence-applies/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c625-keq-k-sort-hook`](c625-keq-k-sort-hook/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6263-k224-step-after-make-zero`](c6263-k224-step-after-make-zero/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c6266-k224b-held-dv-make-zero`](c6266-k224b-held-dv-make-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6267-k224b-held-dv-make-zero-written`](c6267-k224b-held-dv-make-zero-written/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6268-k224b-held-get-make-zero`](c6268-k224b-held-get-make-zero/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6270-k224b-anywhere-head-over-make`](c6270-k224b-anywhere-head-over-make/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c6271-k224b-held-dv-sibling`](c6271-k224b-held-dv-sibling/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6282-k224c-range-held-element`](c6282-k224c-range-held-element/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6292-k224e-hooked-injective-collapse-over-make`](c6292-k224e-hooked-injective-collapse-over-make/end.toml) | `open` | [`kk:t801-injective-function-symbol`](../texts/t801-injective-function-symbol/entry.toml) | 1 + default |
| [`c6294-k224f-bool-oneway-collapse-over-make`](c6294-k224f-bool-oneway-collapse-over-make/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6295-k224f-twohook-make-oneway-collapse`](c6295-k224f-twohook-make-oneway-collapse/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6297-k224f-twohook-lookup-oneway-collapse-over-make`](c6297-k224f-twohook-lookup-oneway-collapse-over-make/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6299-k224g-ctor-nojunk-partial-collapse-over-make`](c6299-k224g-ctor-nojunk-partial-collapse-over-make/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c63-c1-set-concat-common`](c63-c1-set-concat-common/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6301-survkill-kdinjstep-frame-left-at-hooked-sort`](c6301-survkill-kdinjstep-frame-left-at-hooked-sort/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6302-survkill-t493-fn-anywhere-unmarked-equation`](c6302-survkill-t493-fn-anywhere-unmarked-equation/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c6303-survkill-t493-anywhere-top-first`](c6303-survkill-t493-anywhere-top-first/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c6304-survkill-t818-projection-beside-anywhere`](c6304-survkill-t818-projection-beside-anywhere/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c6305-survkill-t818-premise-in-root-class`](c6305-survkill-t818-premise-in-root-class/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c6306-survkill-t818-partner-declaration-anywhere`](c6306-survkill-t818-partner-declaration-anywhere/end.toml) | `open` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 + default |
| [`c6310-survkill-t493-fn-anywhere-same-head`](c6310-survkill-t493-fn-anywhere-same-head/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c6311-survkill-t423-dv-function-value-other-spelling`](c6311-survkill-t423-dv-function-value-other-spelling/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6318-survkill-t836-set-concat-total-shared-t465`](c6318-survkill-t836-set-concat-total-shared-t465/end.toml) | `nomodel` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c6400-plain-total-fn-in-premise`](c6400-plain-total-fn-in-premise/end.toml) | `finals` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c6404-residfix-branch-unwritable`](c6404-residfix-branch-unwritable/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c65-c1-map-key-one-value`](c65-c1-map-key-one-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6600-survctl-kdinjstep-empty-frame-conditioned`](c6600-survctl-kdinjstep-empty-frame-conditioned/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c67-d1-set-order`](c67-d1-set-order/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6702-corpusctl-final-again-after-split`](c6702-corpusctl-final-again-after-split/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c68-d1-map-order`](c68-d1-map-order/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6803-acread-t31-ediv-min-lemmas-ac`](c6803-acread-t31-ediv-min-lemmas-ac/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c69-d1-set-and-map`](c69-d1-set-and-map/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c6900-t493probe-anywhere-equation-second`](c6900-t493probe-anywhere-equation-second/end.toml) | `finals` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 |
| [`c6901-t493probe-anywhere-equation-first`](c6901-t493probe-anywhere-equation-first/end.toml) | `finals` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 |
| [`c6902-acread2-t493-premise-equation-first`](c6902-acread2-t493-premise-equation-first/end.toml) | `finals` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 |
| [`c6903-acread2-t493-premise-equation-second`](c6903-acread2-t493-premise-equation-second/end.toml) | `finals` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 |
| [`c6907-eqprio2-param-instance-equality-withdrawn`](c6907-eqprio2-param-instance-equality-withdrawn/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c6944-mintcensus3-t454-dropped-marks-axiom-and-start`](c6944-mintcensus3-t454-dropped-marks-axiom-and-start/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c6952-mintcensus3-t454-getmint-nested-mint-width`](c6952-mintcensus3-t454-getmint-nested-mint-width/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c7121-keeps2-twohook-unit-writes-empty`](c7121-keeps2-twohook-unit-writes-empty/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7122-keeps2-push-empty-tail-writes-element`](c7122-keeps2-push-empty-tail-writes-element/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7123-keeps2-push-empty-tail-unit-key-inside`](c7123-keeps2-push-empty-tail-unit-key-inside/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7124-keeps2-anywhere-same-head-top-subtree`](c7124-keeps2-anywhere-same-head-top-subtree/end.toml) | `finals` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 |
| [`c7129-keeps3-param-unit-not-unwritable`](c7129-keeps3-param-unit-not-unwritable/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c7130-keeps3-functional-unit-taken-first`](c7130-keeps3-functional-unit-taken-first/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c730-keqite-in-equation`](c730-keqite-in-equation/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7308-readord-and-preds-equals-first`](c7308-readord-and-preds-equals-first/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7309-readord-and-preds-ceil-first`](c7309-readord-and-preds-ceil-first/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c740-floatslice-t143-zero-result-sign-defined`](c740-floatslice-t143-zero-result-sign-defined/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 2 |
| [`c7500-collwrite-t38-unary-unit-beside`](c7500-collwrite-t38-unary-unit-beside/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7501-collwrite-concat-other-operand-sort`](c7501-collwrite-concat-other-operand-sort/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7502-collwrite-t495-keyword-escaped`](c7502-collwrite-t495-keyword-escaped/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c7503-collwrite-t405-hook-name-escaped`](c7503-collwrite-t405-hook-name-escaped/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c7505-collwrite-t806-key-may-be-empty`](c7505-collwrite-t806-key-may-be-empty/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7506-collwrite2-t806-lookup-default-copies`](c7506-collwrite2-t806-lookup-default-copies/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7507-collwrite2-t746-equals-held-dv-spellings`](c7507-collwrite2-t746-equals-held-dv-spellings/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7509-collwrite2-t405-float-literal-escaped-match`](c7509-collwrite2-t405-float-literal-escaped-match/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7510-collwrite2-t405-lemma-literal-escaped`](c7510-collwrite2-t405-lemma-literal-escaped/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7512-collwrite2-t405-escaped-unit-hook-writer`](c7512-collwrite2-t405-escaped-unit-hook-writer/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7513-collwrite2-t405-escaped-twohook-unit`](c7513-collwrite2-t405-escaped-twohook-unit/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c760-kdfloat6-literal-below-threshold`](c760-kdfloat6-literal-below-threshold/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7601-endkind-und-setvar-injective-pair`](c7601-endkind-und-setvar-injective-pair/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c7602-endkind-und-held-dv-no-successor`](c7602-endkind-und-held-dv-no-successor/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7604-endkind-und-held-dv-bool-carrier`](c7604-endkind-und-held-dv-bool-carrier/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7607-endkind-unwr-source-held-dv`](c7607-endkind-unwr-source-held-dv/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7672-endkind2-ctor-eq-dropped-var-existence`](c7672-endkind2-ctor-eq-dropped-var-existence/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c7673-endkind2-keq-overload-member-sift`](c7673-endkind2-keq-overload-member-sift/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c7676-endkind2-ctor-eq-dropped-var-value`](c7676-endkind2-ctor-eq-dropped-var-value/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c7681-endkind3-eq-binding-twice`](c7681-endkind3-eq-binding-twice/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c7682-endkind3-eq-binding-premise`](c7682-endkind3-eq-binding-premise/end.toml) | `finals` | [`kk:t464-total-attribute-alone`](../texts/t464-total-attribute-alone/entry.toml) | 1 |
| [`c7706-eqprio2-param-instance-hook-sentence-withdrawn`](c7706-eqprio2-param-instance-hook-sentence-withdrawn/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c771-strslice-t173-string2base-signed`](c771-strslice-t173-string2base-signed/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7711-hooks4-length-mint-past-width-functional`](c7711-hooks4-length-mint-past-width-functional/end.toml) | `finals` | [`kk:t296-total-silent-hook`](../texts/t296-total-silent-hook/entry.toml) | 1 |
| [`c7715-hooks4-bytes-get-empty-held-index`](c7715-hooks4-bytes-get-empty-held-index/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c772-strslice-t466-string2int-off-syntax`](c772-strslice-t466-string2int-off-syntax/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c7720-hooks4-lookup-default-string2base-empty`](c7720-hooks4-lookup-default-string2base-empty/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c773-strslice-t466-base2string-radix`](c773-strslice-t466-base2string-radix/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c774-strslice-t173-string2base-radix`](c774-strslice-t173-string2base-radix/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c7746-naming-r4name05-next-literal-plain`](c7746-naming-r4name05-next-literal-plain/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c7747-naming-r4name05-next-literal-escaped`](c7747-naming-r4name05-next-literal-escaped/end.toml) | `finals` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 |
| [`c7748-naming-r4name06-ite-literal-plain`](c7748-naming-r4name06-ite-literal-plain/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7749-naming-r4name06-ite-literal-escaped`](c7749-naming-r4name06-ite-literal-escaped/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c775-strslice-t466-string2base-off-digits`](c775-strslice-t466-string2base-off-digits/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c776-strslice-t466-string2base-empty`](c776-strslice-t466-string2base-empty/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c7782-hostsize2-int2bytes`](c7782-hostsize2-int2bytes/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c7784-hostsize2-mint-integer`](c7784-hostsize2-mint-integer/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c7790-eqprio3-arg-and-top-below-symbol`](c7790-eqprio3-arg-and-top-below-symbol/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7841-naming3-r7a01-eq-param-twin`](c7841-naming3-r7a01-eq-param-twin/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c7871-collwrite4-fill-zero-count-arg-maybe-empty`](c7871-collwrite4-fill-zero-count-arg-maybe-empty/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7872-collwrite4-kywd-enum-escaped`](c7872-collwrite4-kywd-enum-escaped/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c7880-collwrite5-list-get`](c7880-collwrite5-list-get/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7881-collwrite5-list-range`](c7881-collwrite5-list-range/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7882-collwrite5-list-update`](c7882-collwrite5-list-update/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7883-collwrite5-list-update-all`](c7883-collwrite5-list-update-all/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7884-collwrite5-list-fill`](c7884-collwrite5-list-fill/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7885-collwrite5-list-size`](c7885-collwrite5-list-size/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7886-collwrite5-list-in`](c7886-collwrite5-list-in/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7887-collwrite5-list-get-mint`](c7887-collwrite5-list-get-mint/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7888-collwrite5-list-update-mint`](c7888-collwrite5-list-update-mint/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7889-collwrite5-list-size-mint`](c7889-collwrite5-list-size-mint/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7890-collwrite5-map-lookup`](c7890-collwrite5-map-lookup/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7891-collwrite5-map-default`](c7891-collwrite5-map-default/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7892-collwrite5-map-choice`](c7892-collwrite5-map-choice/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7893-collwrite5-map-keys-list`](c7893-collwrite5-map-keys-list/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7894-collwrite5-map-values`](c7894-collwrite5-map-values/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7895-collwrite5-map-keys`](c7895-collwrite5-map-keys/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7896-collwrite5-map-remove`](c7896-collwrite5-map-remove/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7897-collwrite5-map-update`](c7897-collwrite5-map-update/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7898-collwrite5-map-size`](c7898-collwrite5-map-size/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7899-collwrite5-set-size`](c7899-collwrite5-set-size/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7900-collwrite5-set-in`](c7900-collwrite5-set-in/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7901-collwrite5-set-difference`](c7901-collwrite5-set-difference/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7902-collwrite5-set-intersection`](c7902-collwrite5-set-intersection/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7903-collwrite5-set-inclusion`](c7903-collwrite5-set-inclusion/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7904-collwrite5-list-get-kept`](c7904-collwrite5-list-get-kept/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7905-collwrite5-map-in-keys`](c7905-collwrite5-map-in-keys/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7906-collwrite5-map-difference`](c7906-collwrite5-map-difference/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7907-collwrite5-map-remove-all`](c7907-collwrite5-map-remove-all/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7908-collwrite5-map-update-all`](c7908-collwrite5-map-update-all/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c7909-collwrite5-map-inclusion`](c7909-collwrite5-map-inclusion/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c791-resid-kept-by-list-get`](c791-resid-kept-by-list-get/end.toml) | `finals/open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 2 + default |
| [`c796-kd790-t790-endian-swapped`](c796-kd790-t790-endian-swapped/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c797-kd790-t790-sign-swapped`](c797-kd790-t790-sign-swapped/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c799-kd790-t790-kywd-renamed`](c799-kd790-t790-kywd-renamed/end.toml) | `open` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 + default |
| [`c80-h1-unhooked-sortint`](c80-h1-unhooked-sortint/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c8003-ctlland-t100-unit-shape-no-form-law-cell`](c8003-ctlland-t100-unit-shape-no-form-law-cell/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c8007-ctlland-t13-link-cut-dropped-taken`](c8007-ctlland-t13-link-cut-dropped-taken/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8011-ctlland-t336-ite-sentence-unread`](c8011-ctlland-t336-ite-sentence-unread/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8013-ctlland-t397-functional-instance-unread`](c8013-ctlland-t397-functional-instance-unread/end.toml) | `open` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 + default |
| [`c8016-ctlland-t451-choice-one-value-unread`](c8016-ctlland-t451-choice-one-value-unread/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8017-ctlland-t493-attribute-only-taken`](c8017-ctlland-t493-attribute-only-taken/end.toml) | `open` | [`kk:t493-injective-attribute-alone`](../texts/t493-injective-attribute-alone/entry.toml) | 1 + default |
| [`c8019-ctlland-t801-injective-word-taken`](c8019-ctlland-t801-injective-word-taken/end.toml) | `open` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 + default |
| [`c8026-ctlland-ite-signature-by-declaration`](c8026-ctlland-ite-signature-by-declaration/end.toml) | `finals` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 |
| [`c8030-ctlland-t244-step-bound-dropped`](c8030-ctlland-t244-step-bound-dropped/end.toml) | `open` | [`kk:t464-total-attribute-alone`](../texts/t464-total-attribute-alone/entry.toml) | 1 + default |
| [`c804-minthooks-padleftmint-host`](c804-minthooks-padleftmint-host/end.toml) | `open` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 + default |
| [`c8049-ctlland-unstg4-keq-ask-unasked`](c8049-ctlland-unstg4-keq-ask-unasked/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c805-minthooks-padrightmint-host`](c805-minthooks-padrightmint-host/end.toml) | `open` | [`kk:t454-sort-parametric-hook-signature`](../texts/t454-sort-parametric-hook-signature/entry.toml) | 1 + default |
| [`c8050-ctlland-unstg4-key-ask-unasked`](c8050-ctlland-unstg4-key-ask-unasked/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c8051-ctlland-unstg4-meet-cut-unread`](c8051-ctlland-unstg4-meet-cut-unread/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c8052-ctlland-unstg4-meet-held-unread`](c8052-ctlland-unstg4-meet-held-unread/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c8053-ctlland-unstg4-meet-split-ticket`](c8053-ctlland-unstg4-meet-split-ticket/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c8054-ctlland-unstg6-meet-key-asks-ticket`](c8054-ctlland-unstg6-meet-key-asks-ticket/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c8055-ctlland-unstg7-meet-pair-whole-unnamed`](c8055-ctlland-unstg7-meet-pair-whole-unnamed/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c81-h2-int-powmod`](c81-h2-int-powmod/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8110-naming4-unit-void`](c8110-naming4-unit-void/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c8231-r9t423-injection-constructor`](c8231-r9t423-injection-constructor/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8234-r9t423-dv-pin`](c8234-r9t423-dv-pin/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8235-r9t423-dv-pin-top`](c8235-r9t423-dv-pin-top/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8241-r9inj-literal-first`](c8241-r9inj-literal-first/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8242-r9inj-membership-first`](c8242-r9inj-membership-first/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8260-burnhost-ite-bool`](c8260-burnhost-ite-bool/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c83-sameends-set-orders`](c83-sameends-set-orders/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c830-kdfloat8-t144-infinity-sign`](c830-kdfloat8-t144-infinity-sign/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c831-kdfloat8-range-one-value`](c831-kdfloat8-range-one-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c835-kdfloat9-range-total-defined`](c835-kdfloat9-range-total-defined/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 2 |
| [`c836-kdfloat10-threshold-one-value`](c836-kdfloat10-threshold-one-value/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8401-r9ovl-family-bridge`](c8401-r9ovl-family-bridge/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8402-r9ovl-diagonal`](c8402-r9ovl-diagonal/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8403-r9ovl-alias-binary`](c8403-r9ovl-alias-binary/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8404-r9ovl-alias-flat`](c8404-r9ovl-alias-flat/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c850-cases1-t714-bool-table`](c850-cases1-t714-bool-table/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c851-cases1-t715-int-min-max-abs`](c851-cases1-t715-int-min-max-abs/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8510-burneq-held-int-ite`](c8510-burneq-held-int-ite/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8512-burneq-empty-numeral`](c8512-burneq-empty-numeral/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8514-burneq-in-decoded`](c8514-burneq-in-decoded/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8515-burneq-anywhere-extra`](c8515-burneq-anywhere-extra/end.toml) | `finals` | [`kk:t818-kore-anywhere-apart`](../texts/t818-kore-anywhere-apart/entry.toml) | 1 |
| [`c852-cases1-t30-orelse-undefined`](c852-cases1-t30-orelse-undefined/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c8520-burneq-comm-result`](c8520-burneq-comm-result/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c8521-burneq-singleton`](c8521-burneq-singleton/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c853-cases1-t30-implies-undefined`](c853-cases1-t30-implies-undefined/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c8661-burn-coll-step-other-sort`](c8661-burn-coll-step-other-sort/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c870-cases2-t730-string-concat`](c870-cases2-t730-string-concat/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8711-r10eq-comm-other-result`](c8711-r10eq-comm-other-result/end.toml) | `finals` | [`kk:t406-ctor-algebraic-attribute`](../texts/t406-ctor-algebraic-attribute/entry.toml) | 1 |
| [`c8760-host-ite-empty-image`](c8760-host-ite-empty-image/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8804-normread-coll-04-a`](c8804-normread-coll-04-a/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8805-normread-coll-04-b`](c8805-normread-coll-04-b/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8950-unit-generated-ground`](c8950-unit-generated-ground/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c8951-unit-extra-generator`](c8951-unit-extra-generator/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c8952-unit-left-only`](c8952-unit-left-only/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c8953-unit-diagonal-equality`](c8953-unit-diagonal-equality/end.toml) | `finals` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c8954-unit-boolean-product`](c8954-unit-boolean-product/end.toml) | `finals` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c8961-naming5-equality-reversed`](c8961-naming5-equality-reversed/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8962-naming5-third-sort`](c8962-naming5-third-sort/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8992-r11fix-ite-float-a`](c8992-r11fix-ite-float-a/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8993-r11fix-ite-float-b`](c8993-r11fix-ite-float-b/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8994-r11fix-ite-nested`](c8994-r11fix-ite-nested/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c8998-r11fix-ite-discard-right`](c8998-r11fix-ite-discard-right/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c8999-r11fix-ite-discard-left`](c8999-r11fix-ite-discard-left/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c90-alias-unused`](c90-alias-unused/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c903-cases3-t105-symbolic-rule`](c903-cases3-t105-symbolic-rule/end.toml) | `finals` | [`kk:t105-concrete-rule`](../texts/t105-concrete-rule/entry.toml) | 1 |
| [`c91-alias-applied`](c91-alias-applied/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9100-r12fix-free-sort-collision`](c9100-r12fix-free-sort-collision/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9101-r12fix-free-sort-apart`](c9101-r12fix-free-sort-apart/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9102-r12fix-singleton-growth`](c9102-r12fix-singleton-growth/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9103-r12fix-bare`](c9103-r12fix-bare/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9104-r12fix-bare-priority`](c9104-r12fix-bare-priority/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9105-r12fix-single-binder`](c9105-r12fix-single-binder/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9106-r12fix-vacuous-binder`](c9106-r12fix-vacuous-binder/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9108-r12fix-reversal-last`](c9108-r12fix-reversal-last/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9109-r12fix-reversal-first`](c9109-r12fix-reversal-first/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9112-r12fix-growing-source`](c9112-r12fix-growing-source/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9132-normread3-payload`](c9132-normread3-payload/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9133-normread3-sort-arg`](c9133-normread3-sort-arg/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9207-r13sound-constructor-image`](c9207-r13sound-constructor-image/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c93-alias-capture-unread`](c93-alias-capture-unread/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c930-kdnank-nan-spelling-keq`](c930-kdnank-nan-spelling-keq/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c9308-r13det-float`](c9308-r13det-float/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9309-r13det-float-reprint`](c9309-r13det-float-reprint/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c931-kdnank-nan-spelling-set`](c931-kdnank-nan-spelling-set/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c9315-r13det-float-three`](c9315-r13det-float-three/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c932-kdnank-nan-spelling-map`](c932-kdnank-nan-spelling-map/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c933-kdnank-t143-nan-neg-rest`](c933-kdnank-t143-nan-neg-rest/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c9402-thin-literal-two-rules-one-spelling`](c9402-thin-literal-two-rules-one-spelling/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9403-thin-literal-two-rules-two-spellings`](c9403-thin-literal-two-rules-two-spellings/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9410-thin-literal-two-paths`](c9410-thin-literal-two-paths/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9411-thin-literal-two-paths-respelled`](c9411-thin-literal-two-paths-respelled/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9412-thin-literal-two-rules-same-case`](c9412-thin-literal-two-rules-same-case/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9413-thin-literal-two-rules-letter-case`](c9413-thin-literal-two-rules-letter-case/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9414-thin-literal-two-rules-wide-signature`](c9414-thin-literal-two-rules-wide-signature/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9415-thin-literal-two-rules-wide-signature-respelled`](c9415-thin-literal-two-rules-wide-signature-respelled/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9419-thin-literal-long-spelling-matched`](c9419-thin-literal-long-spelling-matched/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9420-thin-nan-two-rules`](c9420-thin-nan-two-rules/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9421-thin-nan-two-rules-letter-case`](c9421-thin-nan-two-rules-letter-case/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9422-wide-literal-two-rules`](c9422-wide-literal-two-rules/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9423-wide-literal-two-rules-letter-case`](c9423-wide-literal-two-rules-letter-case/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9450-duplicate-rules-once`](c9450-duplicate-rules-once/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9451-duplicate-rules-twice`](c9451-duplicate-rules-twice/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9452-finite-rule-countdown`](c9452-finite-rule-countdown/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9457-growing-equation-sibling`](c9457-growing-equation-sibling/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9467-finite-rule-countdown-long`](c9467-finite-rule-countdown-long/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9472-owise-value-conclusion-wrapped-fact-first`](c9472-owise-value-conclusion-wrapped-fact-first/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c9473-owise-value-conclusion-wrapped-fact-last`](c9473-owise-value-conclusion-wrapped-fact-last/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c9474-owise-value-implication-wrapped-fact-first`](c9474-owise-value-implication-wrapped-fact-first/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c9475-owise-value-implication-wrapped-fact-last`](c9475-owise-value-implication-wrapped-fact-last/end.toml) | `nomodel` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 |
| [`c9476-rule-wrapped-fact-first`](c9476-rule-wrapped-fact-first/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9477-rule-wrapped-fact-last`](c9477-rule-wrapped-fact-last/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c950-kdunnamed-sign-of-neg-nan`](c950-kdunnamed-sign-of-neg-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c951-kdunnamed-keq-neg-nan`](c951-kdunnamed-keq-neg-nan/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 |
| [`c9543-anywhere-function-symbol-equations-taken`](c9543-anywhere-function-symbol-equations-taken/end.toml) | `finals` | [`kk:t490-anywhere-symbol-attribute`](../texts/t490-anywhere-symbol-attribute/entry.toml) | 1 |
| [`c9550-rule-as-ethereum-cell-joined-account-key`](c9550-rule-as-ethereum-cell-joined-account-key/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9553-rule-as-over-injection`](c9553-rule-as-over-injection/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9554-rule-cell-map-two-entries-transfer`](c9554-rule-cell-map-two-entries-transfer/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9556-rule-two-map-sorts-one-step`](c9556-rule-two-map-sorts-one-step/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9557-rule-map-constant-and-joined-keys`](c9557-rule-map-constant-and-joined-keys/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9561-rule-ite-in-requires`](c9561-rule-ite-in-requires/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9562-rule-exists-right-side-forced-witness`](c9562-rule-exists-right-side-forced-witness/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9563-initializer-pgm-config-variable`](c9563-initializer-pgm-config-variable/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9600-guard-equals-several-element-value`](c9600-guard-equals-several-element-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9601-guard-equals-injection-triangle-value`](c9601-guard-equals-injection-triangle-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9602-guard-not-equals-several-element-value`](c9602-guard-not-equals-several-element-value/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c9603-guard-not-equals-injection-triangle-value`](c9603-guard-not-equals-injection-triangle-value/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c9604-premise-equals-injection-triangle-value`](c9604-premise-equals-injection-triangle-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9605-premise-not-equals-injection-triangle-value`](c9605-premise-not-equals-injection-triangle-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9606-eq-rhs-premise-var-injection-triangle-value`](c9606-eq-rhs-premise-var-injection-triangle-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9607-premise-twice-injection-triangle-value`](c9607-premise-twice-injection-triangle-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c9608-guard-equals-partial-function-value`](c9608-guard-equals-partial-function-value/end.toml) | `open` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 + default |
| [`c97-kerr-t100-unit`](c97-kerr-t100-unit/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c9721-unit-common-lower-law-value`](c9721-unit-common-lower-law-value/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c9722-unit-common-lower-law-value-equation`](c9722-unit-common-lower-law-value-equation/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c9724-anywhere-function-variable-left-no-one-way`](c9724-anywhere-function-variable-left-no-one-way/end.toml) | `open` | [`kk:t400-ctor-functional`](../texts/t400-ctor-functional/entry.toml) | 1 + default |
| [`c9725-unit-common-lower-one-law-open`](c9725-unit-common-lower-one-law-open/end.toml) | `open` | [`kk:t396-ctor-attribute-alone`](../texts/t396-ctor-attribute-alone/entry.toml) | 1 + default |
| [`c9760-hostsize3-concat-depth8`](c9760-hostsize3-concat-depth8/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c9762-hostsize3-concat-depth16`](c9762-hostsize3-concat-depth16/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c9763-hostsize3-length-depth8`](c9763-hostsize3-length-depth8/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c9764-hostsize3-length-depth16`](c9764-hostsize3-length-depth16/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c9765-hostsize3-concat-bound-variable`](c9765-hostsize3-concat-bound-variable/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c9772-hostsize4-concat-past-budget`](c9772-hostsize4-concat-past-budget/end.toml) | `finals` | [`kk:t790-hook-constant-recognition`](../texts/t790-hook-constant-recognition/entry.toml) | 1 |
| [`c98-kerr-t100-unit-step`](c98-kerr-t100-unit-step/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |
| [`c980-kdweaker-keq-neg-nan-number`](c980-kdweaker-keq-neg-nan-number/end.toml) | `open` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c9802-mirrored-equation-ordering-sibling-fact`](c9802-mirrored-equation-ordering-sibling-fact/end.toml) | `nomodel` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c981-kdweaker-sign-abs-range`](c981-kdweaker-sign-abs-range/end.toml) | `finals` | [`kk:t405-hook-attribute`](../texts/t405-hook-attribute/entry.toml) | 1 + default |
| [`c9810-plain-total-fn-in-premise-reordered`](c9810-plain-total-fn-in-premise-reordered/end.toml) | `finals` | [`kk:t465-total-with-function`](../texts/t465-total-with-function/entry.toml) | 1 |
| [`c9815-written-values-ctor-and-other-a`](c9815-written-values-ctor-and-other-a/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9816-written-values-ctor-and-other-b`](c9816-written-values-ctor-and-other-b/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9817-written-values-two-ties-a`](c9817-written-values-two-ties-a/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9818-written-values-two-ties-b`](c9818-written-values-two-ties-b/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9856-held-class-terminating-first`](c9856-held-class-terminating-first/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9858-held-value-over-premise-stop-a`](c9858-held-value-over-premise-stop-a/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9860-held-class-past-budget`](c9860-held-class-past-budget/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c9861-held-class-later-outranks`](c9861-held-class-later-outranks/end.toml) | `finals` | [`kk:t397-functional-attribute-alone`](../texts/t397-functional-attribute-alone/entry.toml) | 1 |
| [`c99-kerr-t100-unit-unruled`](c99-kerr-t100-unit-unruled/end.toml) | `finals` | [`kk:t100-ctor-unit`](../texts/t100-ctor-unit/entry.toml) | 1 |

</details>

## collections

_156 controls._

<details>
<summary>Show all 156 `collections` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c10157-range-element-foreign-value-meet`](c10157-range-element-foreign-value-meet/end.toml) | `finals` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 |
| [`c102-kerr-t35-implies-kept`](c102-kerr-t35-implies-kept/end.toml) | `nomodel` | [`kk:t35-set-concat-overlap`](../texts/t35-set-concat-overlap/entry.toml) | 1 |
| [`c1020-listoff-t356-make`](c1020-listoff-t356-make/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c1021-listoff-t356-updateall`](c1021-listoff-t356-updateall/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c1022-listoff-t356-fill`](c1022-listoff-t356-fill/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c1023-listmint-t456-in-range`](c1023-listmint-t456-in-range/end.toml) | `finals` | [`kk:t456-list-mint-variants-off-range`](../texts/t456-list-mint-variants-off-range/entry.toml) | 1 |
| [`c1024-listin-t504-values`](c1024-listin-t504-values/end.toml) | `finals` | [`kk:t504-list-membership-list2set`](../texts/t504-list-membership-list2set/entry.toml) | 1 |
| [`c10651-t193-set-assoc-permuted-kept-applied`](c10651-t193-set-assoc-permuted-kept-applied/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c10652-t193-map-assoc-permuted-kept-applied`](c10652-t193-map-assoc-permuted-kept-applied/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c10657-t193-list-size-element-int-kept-applied`](c10657-t193-list-size-element-int-kept-applied/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c1080-maplists-t451-one-entry-per-key`](c1080-maplists-t451-one-entry-per-key/end.toml) | `finals` | [`kk:t451-collection-member-order`](../texts/t451-collection-member-order/entry.toml) | 1 |
| [`c110-guard-set-concat-overlap`](c110-guard-set-concat-overlap/end.toml) | `finals` | [`kk:t35-set-concat-overlap`](../texts/t35-set-concat-overlap/entry.toml) | 1 |
| [`c11200-rat-add-foreign-ground-match`](c11200-rat-add-foreign-ground-match/end.toml) | `finals` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 |
| [`c1131-kdcollq2-t451-set2list-integers`](c1131-kdcollq2-t451-set2list-integers/end.toml) | `finals` | [`kk:t451-collection-member-order`](../texts/t451-collection-member-order/entry.toml) | 1 |
| [`c11401-list-make-past-host-size-rule`](c11401-list-make-past-host-size-rule/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c11402-list-make-past-host-size-start`](c11402-list-make-past-host-size-start/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c11403-list-make-size-past-host-size`](c11403-list-make-size-past-host-size/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c11404-list-make-size-past-host-size-bound`](c11404-list-make-size-past-host-size-bound/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c11732-premise-collection-element-below-loose`](c11732-premise-collection-element-below-loose/end.toml) | `finals` | [`kk:t38-collection-patterns`](../texts/t38-collection-patterns/entry.toml) | 1 |
| [`c11737-premise-rederive-nested-splits-b`](c11737-premise-rederive-nested-splits-b/end.toml) | `finals` | [`kk:t38-collection-patterns`](../texts/t38-collection-patterns/entry.toml) | 1 |
| [`c11747-premise-rederive-split-b`](c11747-premise-rederive-split-b/end.toml) | `finals` | [`kk:t38-collection-patterns`](../texts/t38-collection-patterns/entry.toml) | 1 |
| [`c11770-premise-loose-held-exists-a`](c11770-premise-loose-held-exists-a/end.toml) | `finals` | [`kk:t38-collection-patterns`](../texts/t38-collection-patterns/entry.toml) | 1 |
| [`c11771-premise-loose-held-exists-b`](c11771-premise-loose-held-exists-b/end.toml) | `finals` | [`kk:t38-collection-patterns`](../texts/t38-collection-patterns/entry.toml) | 1 |
| [`c11779-premise-rederive-split-verdict-kept-a`](c11779-premise-rederive-split-verdict-kept-a/end.toml) | `finals` | [`kk:t38-collection-patterns`](../texts/t38-collection-patterns/entry.toml) | 1 |
| [`c11795-premise-rederive-split-verdict-kept-b`](c11795-premise-rederive-split-verdict-kept-b/end.toml) | `finals` | [`kk:t38-collection-patterns`](../texts/t38-collection-patterns/entry.toml) | 1 |
| [`c1203-kdparam-t207-free-other-sig`](c1203-kdparam-t207-free-other-sig/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c1240-kdlist-t356-updateall-from-back`](c1240-kdlist-t356-updateall-from-back/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c1241-kdlist-t356-fill-from-back`](c1241-kdlist-t356-fill-from-back/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c1242-kdlist-t456-get-off-list`](c1242-kdlist-t456-get-off-list/end.toml) | `open` | [`kk:t456-list-mint-variants-off-range`](../texts/t456-list-mint-variants-off-range/entry.toml) | 1 + default |
| [`c12429-attr-form-element-payload-beside-declared`](c12429-attr-form-element-payload-beside-declared/end.toml) | `open` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 + default |
| [`c1243-kdlist-t456-update-off-list`](c1243-kdlist-t456-update-off-list/end.toml) | `open` | [`kk:t456-list-mint-variants-off-range`](../texts/t456-list-mint-variants-off-range/entry.toml) | 1 + default |
| [`c1244-kdlist-t456-update-top-bit`](c1244-kdlist-t456-update-top-bit/end.toml) | `open` | [`kk:t456-list-mint-variants-off-range`](../texts/t456-list-mint-variants-off-range/entry.toml) | 1 + default |
| [`c1245-kdlist-t356-make-updateall-fill-values`](c1245-kdlist-t356-make-updateall-fill-values/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c1250-kdt764val-t764-rest-pair`](c1250-kdt764val-t764-rest-pair/end.toml) | `open` | [`kk:t764-array-sort`](../texts/t764-array-sort/entry.toml) | 1 + default |
| [`c12501-list-make-held-unit-pattern`](c12501-list-make-held-unit-pattern/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c12502-list-make-held-get`](c12502-list-make-held-get/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c12503-list-make-held-in`](c12503-list-make-held-in/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c12504-list-make-held-concat-size`](c12504-list-make-held-concat-size/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c12505-list-make-held-size-mint`](c12505-list-make-held-size-mint/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c12506-list-size-make-below-cut`](c12506-list-size-make-below-cut/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c12512-list-unit-against-held-concat`](c12512-list-unit-against-held-concat/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c12513-list-make-held-second-against-unit`](c12513-list-make-held-second-against-unit/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c12514-list-make-held-first-against-unit`](c12514-list-make-held-first-against-unit/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c1263-kdt764fix-t764-evaluated-update`](c1263-kdt764fix-t764-evaluated-update/end.toml) | `open` | [`kk:t764-array-sort`](../texts/t764-array-sort/entry.toml) | 1 + default |
| [`c1338-t495-described-defined`](c1338-t495-described-defined/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c1402-rangebuf-t469-merged-find-range`](c1402-rangebuf-t469-merged-find-range/end.toml) | `finals` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 + default |
| [`c1403-rangebuf-t469-empty-range-element`](c1403-rangebuf-t469-empty-range-element/end.toml) | `finals` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 + default |
| [`c1404-rangebuf-t355-lookup-off-domain`](c1404-rangebuf-t355-lookup-off-domain/end.toml) | `finals` | [`kk:t355-rangemap-off-domain`](../texts/t355-rangemap-off-domain/entry.toml) | 1 + default |
| [`c1405-rangebuf-t355-concat-overlap`](c1405-rangebuf-t355-concat-overlap/end.toml) | `finals` | [`kk:t355-rangemap-off-domain`](../texts/t355-rangemap-off-domain/entry.toml) | 1 + default |
| [`c1406-rangebuf-t565-update`](c1406-rangebuf-t565-update/end.toml) | `finals` | [`kk:t565-rangemap-lookup-update`](../texts/t565-rangemap-lookup-update/entry.toml) | 1 |
| [`c1407-rangebuf-t359-remove`](c1407-rangebuf-t359-remove/end.toml) | `finals` | [`kk:t359-rangemap-remove-absent`](../texts/t359-rangemap-remove-absent/entry.toml) | 1 |
| [`c1408-rangebuf-t717-update-improper`](c1408-rangebuf-t717-update-improper/end.toml) | `finals` | [`kk:t717-rangemap-update-improper-range`](../texts/t717-rangemap-update-improper-range/entry.toml) | 1 + default |
| [`c1409-rangebuf-t717-remove-improper`](c1409-rangebuf-t717-remove-improper/end.toml) | `finals` | [`kk:t717-rangemap-update-improper-range`](../texts/t717-rangemap-update-improper-range/entry.toml) | 1 |
| [`c1410-rangebuf-t355-find-range-off-domain`](c1410-rangebuf-t355-find-range-off-domain/end.toml) | `finals` | [`kk:t355-rangemap-off-domain`](../texts/t355-rangemap-off-domain/entry.toml) | 1 + default |
| [`c1411-rangebuf-rangemap-stands`](c1411-rangebuf-rangemap-stands/end.toml) | `finals` | [`kk:t735-rangemap-unit-in-keys-or-default`](../texts/t735-rangemap-unit-in-keys-or-default/entry.toml) | 1 |
| [`c1412-range4-rangemap-two-maps`](c1412-range4-rangemap-two-maps/end.toml) | `finals` | [`kk:t737-rangemap-difference-update-all`](../texts/t737-rangemap-difference-update-all/entry.toml) | 1 + default |
| [`c1413-range5-rangemap-keys-lists`](c1413-range5-rangemap-keys-lists/end.toml) | `finals` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 + default |
| [`c1414-range5-t469-choice-empty`](c1414-range5-t469-choice-empty/end.toml) | `finals` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 + default |
| [`c1415-range5-t716-choice-rest`](c1415-range5-t716-choice-rest/end.toml) | `finals` | [`kk:t355-rangemap-off-domain`](../texts/t355-rangemap-off-domain/entry.toml) | 1 |
| [`c1610-t799-fill-negative-length`](c1610-t799-fill-negative-length/end.toml) | `open` | [`kk:t799-list-fill-negative-length`](../texts/t799-list-fill-negative-length/entry.toml) | 1 + default |
| [`c1611-t799-t356-fill-negative-past-end`](c1611-t799-t356-fill-negative-past-end/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c1619-hookeqc-t34-list-unit-false-kept`](c1619-hookeqc-t34-list-unit-false-kept/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c1621-hookeqc2-t34-list-unit-left-false-kept`](c1621-hookeqc2-t34-list-unit-left-false-kept/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c1622-hookeqc2-t34-list-assoc-permuted-kept`](c1622-hookeqc2-t34-list-assoc-permuted-kept/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c1700-r51a-t717-remove-all-improper`](c1700-r51a-t717-remove-all-improper/end.toml) | `finals` | [`kk:t717-rangemap-update-improper-range`](../texts/t717-rangemap-update-improper-range/entry.toml) | 1 |
| [`c1784-kdfollowc-t469-rangemap-nonlinear`](c1784-kdfollowc-t469-rangemap-nonlinear/end.toml) | `open` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 + default |
| [`c1788-kdt806-t806-element-non-int-bound`](c1788-kdt806-t806-element-non-int-bound/end.toml) | `finals` | [`kk:t806-rangemap-non-int-arguments`](../texts/t806-rangemap-non-int-arguments/entry.toml) | 1 |
| [`c1789-kdt806-t806-update-non-int-bound`](c1789-kdt806-t806-update-non-int-bound/end.toml) | `finals` | [`kk:t806-rangemap-non-int-arguments`](../texts/t806-rangemap-non-int-arguments/entry.toml) | 1 |
| [`c1790-kdt806-t806-remove-non-int-bound`](c1790-kdt806-t806-remove-non-int-bound/end.toml) | `finals` | [`kk:t806-rangemap-non-int-arguments`](../texts/t806-rangemap-non-int-arguments/entry.toml) | 1 |
| [`c1791-kdt806-t806-key-non-int`](c1791-kdt806-t806-key-non-int/end.toml) | `finals` | [`kk:t806-rangemap-non-int-arguments`](../texts/t806-rangemap-non-int-arguments/entry.toml) | 1 |
| [`c1792-kdt806-t806-lookup-non-int`](c1792-kdt806-t806-lookup-non-int/end.toml) | `finals` | [`kk:t806-rangemap-non-int-arguments`](../texts/t806-rangemap-non-int-arguments/entry.toml) | 1 |
| [`c1793-kdt806-t806-element-non-int-upper`](c1793-kdt806-t806-element-non-int-upper/end.toml) | `finals` | [`kk:t806-rangemap-non-int-arguments`](../texts/t806-rangemap-non-int-arguments/entry.toml) | 1 |
| [`c1908-kdlistpat-t38-list-no-frame-longer`](c1908-kdlistpat-t38-list-no-frame-longer/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c1911-kdlistpat-t38-list-ends-overlap`](c1911-kdlistpat-t38-list-ends-overlap/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c1912-kdlistpat-t38-list-frame-two-items`](c1912-kdlistpat-t38-list-frame-two-items/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c1985-kdcollset2-t38-cell-set-pattern`](c1985-kdcollset2-t38-cell-set-pattern/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c2051-kdt260apart-cell-meets-collection`](c2051-kdt260apart-cell-meets-collection/end.toml) | `open` | [`kk:t260-cell-collection-subsort`](../texts/t260-cell-collection-subsort/entry.toml) | 1 + default |
| [`c2095-kdt469apart-t469-ranges-apart`](c2095-kdt469apart-t469-ranges-apart/end.toml) | `open` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 + default |
| [`c2125-kdnomutstruct-t764-maps-array-text`](c2125-kdnomutstruct-t764-maps-array-text/end.toml) | `open` | [`kk:t764-array-sort`](../texts/t764-array-sort/entry.toml) | 1 + default |
| [`c2130-choicekeys-t716-unbound-key-apart`](c2130-choicekeys-t716-unbound-key-apart/end.toml) | `finals` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 |
| [`c2133-choicekeys-t716-disjoint-maps-apart`](c2133-choicekeys-t716-disjoint-maps-apart/end.toml) | `finals` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 |
| [`c2181-choiceeq-t716-keq-choice`](c2181-choiceeq-t716-keq-choice/end.toml) | `finals` | [`kk:t716-rangemap-choice-which-key`](../texts/t716-rangemap-choice-which-key/entry.toml) | 1 + default |
| [`c2182-choiceeq2-t716-keq-bound-key`](c2182-choiceeq2-t716-keq-bound-key/end.toml) | `open` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 + default |
| [`c2186-kdt469apart-t469-hook-declared-sort`](c2186-kdt469apart-t469-hook-declared-sort/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c230-collslice-t207-cell-set-shared`](c230-collslice-t207-cell-set-shared/end.toml) | `finals` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c243-collslice-t356-get-off-range`](c243-collslice-t356-get-off-range/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c244-collslice-t356-update-from-back`](c244-collslice-t356-update-from-back/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c250-collslice-list-step-build`](c250-collslice-list-step-build/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c2774-listcell-t446-list-nojunk-dropped`](c2774-listcell-t446-list-nojunk-dropped/end.toml) | `finals` | [`kk:t813-list-cell-collection`](../texts/t813-list-cell-collection/entry.toml) | 1 |
| [`c3570-condnfnarrow-cell-nojunk-apart-splits`](c3570-condnfnarrow-cell-nojunk-apart-splits/end.toml) | `finals` | [`kk:t813-list-cell-collection`](../texts/t813-list-cell-collection/entry.toml) | 1 |
| [`c3590-kdmultiframe-t812-cell-set-two-frames`](c3590-kdmultiframe-t812-cell-set-two-frames/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c3596-param2-t456-update-top-bit-instance`](c3596-param2-t456-update-top-bit-instance/end.toml) | `open` | [`kk:t456-list-mint-variants-off-range`](../texts/t456-list-mint-variants-off-range/entry.toml) | 1 + default |
| [`c3661-ffifree-t207-below-kitem-unwritable`](c3661-ffifree-t207-below-kitem-unwritable/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c421-nd-t206-choice-empty`](c421-nd-t206-choice-empty/end.toml) | `open` | [`kk:t206-collection-order-choice`](../texts/t206-collection-order-choice/entry.toml) | 1 + default |
| [`c422-nd-t451-choice-numerals`](c422-nd-t451-choice-numerals/end.toml) | `finals` | [`kk:t451-collection-member-order`](../texts/t451-collection-member-order/entry.toml) | 1 |
| [`c423-nd-t451-choice-written-order`](c423-nd-t451-choice-written-order/end.toml) | `finals` | [`kk:t451-collection-member-order`](../texts/t451-collection-member-order/entry.toml) | 1 |
| [`c424-nd-t451-map-choice`](c424-nd-t451-map-choice/end.toml) | `finals` | [`kk:t451-collection-member-order`](../texts/t451-collection-member-order/entry.toml) | 1 |
| [`c4330-hookeq4-t34-list-ground-permuted`](c4330-hookeq4-t34-list-ground-permuted/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4463-singlesb3-t465-hook-no-total-model`](c4463-singlesb3-t465-hook-no-total-model/end.toml) | `finals` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 |
| [`c4502-listhole-nojunk-list-in-nomodel`](c4502-listhole-nojunk-list-in-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4503-listhole-nojunk-list-commute-nomodel`](c4503-listhole-nojunk-list-commute-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4504-listhole2-nojunk-list-inj-nomodel`](c4504-listhole2-nojunk-list-inj-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4505-listhole2-nojunk-list-exists-nomodel`](c4505-listhole2-nojunk-list-exists-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4580-njcount-world-list-unapplied-consistent`](c4580-njcount-world-list-unapplied-consistent/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4581-njcount-world-list-commute-nomodel`](c4581-njcount-world-list-commute-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4582-njcount-io-no-error-form`](c4582-njcount-io-no-error-form/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c4672-hookreada-t564-push-false-nomodel`](c4672-hookreada-t564-push-false-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4673-hookreada-t503-union-false-nomodel`](c4673-hookreada-t503-union-false-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4993-listhole-nojunk-list-commute-apart-nomodel`](c4993-listhole-nojunk-list-commute-apart-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c4994-listhole2-nojunk-list-inj-apart-nomodel`](c4994-listhole2-nojunk-list-inj-apart-nomodel/end.toml) | `nomodel` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c5444-kditeprobe-keqite-instance-total-unwritten`](c5444-kditeprobe-keqite-instance-total-unwritten/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c5445-kditeprobe-keqite-instance-total-unjunked`](c5445-kditeprobe-keqite-instance-total-unjunked/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c5446-kditeprobe-keqite-mirror-instance-total-unjunked`](c5446-kditeprobe-keqite-mirror-instance-total-unjunked/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c5447-kditefix-keqite-instance-functional-unjunked`](c5447-kditefix-keqite-instance-functional-unjunked/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c5645-n2gap-t446-map-cell-collection`](c5645-n2gap-t446-map-cell-collection/end.toml) | `finals` | [`kk:t446-cell-collection-nojunk-erratum`](../texts/t446-cell-collection-nojunk-erratum/entry.toml) | 1 |
| [`c5770-n1c-t451-choice-inspected`](c5770-n1c-t451-choice-inspected/end.toml) | `open` | [`kk:t451-collection-member-order`](../texts/t451-collection-member-order/entry.toml) | 1 + default |
| [`c5783-closecouple-nojunk-element-decides`](c5783-closecouple-nojunk-element-decides/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c5795-n3s4-t469-nonpair-range-element`](c5795-n3s4-t469-nonpair-range-element/end.toml) | `open` | [`kk:t469-rangemap-element-choice-writings`](../texts/t469-rangemap-element-choice-writings/entry.toml) | 1 + default |
| [`c581-collslice-t356-range-off-range`](c581-collslice-t356-range-off-range/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c582-collslice-t356-range-negative`](c582-collslice-t356-range-negative/end.toml) | `open` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 + default |
| [`c623-keqite-instance-two-params`](c623-keqite-instance-two-params/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c6261-k224-size-of-make-zero`](c6261-k224-size-of-make-zero/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6262-k224-function-of-make-zero`](c6262-k224-function-of-make-zero/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6264-k224-size-of-range-empty`](c6264-k224-size-of-range-empty/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6265-k224-size-of-set-difference`](c6265-k224-size-of-set-difference/end.toml) | `finals` | [`kk:t503-set-difference-intersection`](../texts/t503-set-difference-intersection/entry.toml) | 1 + default |
| [`c6269-k224b-equated-head-over-make`](c6269-k224b-equated-head-over-make/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6280-k224c-swapped-equation-over-make`](c6280-k224c-swapped-equation-over-make/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6281-k224c-sort-collapse-over-make`](c6281-k224c-sort-collapse-over-make/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6283-k224c-read-sort-collapse-over-make`](c6283-k224c-read-sort-collapse-over-make/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6284-k224c-argument-sort-equated-under-head`](c6284-k224c-argument-sort-equated-under-head/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6286-k224c-projection-collapse-over-make`](c6286-k224c-projection-collapse-over-make/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6290-k224d-nojunk-unlisted-projection-collapse-over-make`](c6290-k224d-nojunk-unlisted-projection-collapse-over-make/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6291-k224e-hooked-oneway-collapse-over-make`](c6291-k224e-hooked-oneway-collapse-over-make/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6298-k224f-hooked-lookup-oneway-collapse-over-make`](c6298-k224f-hooked-lookup-oneway-collapse-over-make/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c6307-survkill-t34-hook-sibling-set-order`](c6307-survkill-t34-hook-sibling-set-order/end.toml) | `finals` | [`kk:t503-set-difference-intersection`](../texts/t503-set-difference-intersection/entry.toml) | 1 |
| [`c64-c1-map-lookup-disjoint`](c64-c1-map-lookup-disjoint/end.toml) | `finals` | [`kk:t37-map-lookup-missing`](../texts/t37-map-lookup-missing/entry.toml) | 1 |
| [`c7001-survmiss-t356-size-of-make-in-range`](c7001-survmiss-t356-size-of-make-in-range/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c7127-keeps3-empty-frame-param-unit-not-taken`](c7127-keeps3-empty-frame-param-unit-not-taken/end.toml) | `finals` | [`kk:t38-collection-patterns`](../texts/t38-collection-patterns/entry.toml) | 1 |
| [`c7128-keeps3-push-concat-mixed-sorts-not-taken`](c7128-keeps3-push-concat-mixed-sorts-not-taken/end.toml) | `finals` | [`kk:t564-list-push`](../texts/t564-list-push/entry.toml) | 1 |
| [`c7511-collwrite2-t451-values-all-pairs`](c7511-collwrite2-t451-values-all-pairs/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c7686-endkind4-unwritable-two-sorts`](c7686-endkind4-unwritable-two-sorts/end.toml) | `unsupported` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c780-nd-t451-choice-int-injections`](c780-nd-t451-choice-int-injections/end.toml) | `finals` | [`kk:t451-collection-member-order`](../texts/t451-collection-member-order/entry.toml) | 1 |
| [`c7870-collwrite4-range-concat-other-sort`](c7870-collwrite4-range-concat-other-sort/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c798-kd790-t790-id-renamed`](c798-kd790-t790-id-renamed/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c8010-ctlland-t207-free-off-sort-rest-taken`](c8010-ctlland-t207-free-off-sort-rest-taken/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c8057-ctlland-hookkept-library-lemma-kept`](c8057-ctlland-hookkept-library-lemma-kept/end.toml) | `finals` | [`kk:t564-list-push`](../texts/t564-list-push/entry.toml) | 1 |
| [`c8230-r9t423-cut-unwritable`](c8230-r9t423-cut-unwritable/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c8662-burn-coll-cut-back`](c8662-burn-coll-cut-back/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c8665-burn-coll-name-other-sort`](c8665-burn-coll-name-other-sort/end.toml) | `finals` | [`kk:t356-list-off-range`](../texts/t356-list-off-range/entry.toml) | 1 |
| [`c8941-burnmisc-difference-nonempty`](c8941-burnmisc-difference-nonempty/end.toml) | `finals` | [`kk:t35-set-concat-overlap`](../texts/t35-set-concat-overlap/entry.toml) | 1 |
| [`c900-cases3-t34-list-order`](c900-cases3-t34-list-order/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c901-cases3-t34-set-values`](c901-cases3-t34-set-values/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c902-cases3-t34-map-values`](c902-cases3-t34-map-values/end.toml) | `finals` | [`kk:t34-collection-values`](../texts/t34-collection-values/entry.toml) | 1 |
| [`c970-cases4-t791-list-get-in-range`](c970-cases4-t791-list-get-in-range/end.toml) | `finals` | [`kk:t791-list-get-in-range`](../texts/t791-list-get-in-range/entry.toml) | 1 |
| [`c9720-unwritable-element-at-other-argument-sort`](c9720-unwritable-element-at-other-argument-sort/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |
| [`c996-kdworld-t771-remove-unnamed`](c996-kdworld-t771-remove-unnamed/end.toml) | `open` | [`kk:t207-hook-result-sort`](../texts/t207-hook-result-sort/entry.toml) | 1 + default |

</details>

## connectives

_219 controls._

<details>
<summary>Show all 219 `connectives` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c10200-setvar-pair-beside-constructor`](c10200-setvar-pair-beside-constructor/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c1040-gram-iff-forall-floor`](c1040-gram-iff-forall-floor/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c10402-c10reads2-onepoint-below-ceil`](c10402-c10reads2-onepoint-below-ceil/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c10513-t11-not-in-beside-next`](c10513-t11-not-in-beside-next/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c10960-retryprem-conjunct-ground-left-premise-variable`](c10960-retryprem-conjunct-ground-left-premise-variable/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c10961-retryprem-ground-left-premise-variable`](c10961-retryprem-ground-left-premise-variable/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c10962-retryprem-conjunct-premise-unsatisfiable`](c10962-retryprem-conjunct-premise-unsatisfiable/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10963-retryprem-nested-premise-unsatisfiable`](c10963-retryprem-nested-premise-unsatisfiable/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10964-retryprem-right-side-reads-premise-variable`](c10964-retryprem-right-side-reads-premise-variable/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10968-retryprem-lower-number-premise-unsatisfiable`](c10968-retryprem-lower-number-premise-unsatisfiable/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10973-retryprem-bottom-conjunct-no-witness`](c10973-retryprem-bottom-conjunct-no-witness/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c10976-retryprem-variable-left-right-reads-premise-variable`](c10976-retryprem-variable-left-right-reads-premise-variable/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10977-retryprem-negated-exists-empty`](c10977-retryprem-negated-exists-empty/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10978-retryprem-negated-exists-witnessed`](c10978-retryprem-negated-exists-witnessed/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10979-retryprem-guarded-term-premise-shut-variable`](c10979-retryprem-guarded-term-premise-shut-variable/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c10980-retryprem-premise-element-second`](c10980-retryprem-premise-element-second/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10981-retryprem-frame-below-loose-argument`](c10981-retryprem-frame-below-loose-argument/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c10982-retryprem-frame-below-loose-ground-argument`](c10982-retryprem-frame-below-loose-ground-argument/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11701-premise-in-element-second-top`](c11701-premise-in-element-second-top/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11702-premise-in-element-first-right-reads`](c11702-premise-in-element-first-right-reads/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11703-premise-in-element-second-right-reads`](c11703-premise-in-element-second-right-reads/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11705-premise-in-element-second-exists`](c11705-premise-in-element-second-exists/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11706-premise-in-element-first-owise`](c11706-premise-in-element-first-owise/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11707-premise-in-element-second-owise`](c11707-premise-in-element-second-owise/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11708-premise-in-variables-first-valued`](c11708-premise-in-variables-first-valued/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c11709-premise-in-variables-second-valued`](c11709-premise-in-variables-second-valued/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11711-premise-in-variables-one-way-first`](c11711-premise-in-variables-one-way-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11712-premise-in-variables-onepoint-swapped`](c11712-premise-in-variables-onepoint-swapped/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11713-premise-in-onepoint-first-owise`](c11713-premise-in-onepoint-first-owise/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11714-premise-in-onepoint-second-owise`](c11714-premise-in-onepoint-second-owise/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11715-premise-in-collection-pattern-first`](c11715-premise-in-collection-pattern-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11731-premise-collection-frame-loose-twice`](c11731-premise-collection-frame-loose-twice/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c11735-premise-collection-frame-below-loose-under-or`](c11735-premise-collection-frame-below-loose-under-or/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c11739-premise-rederive-outer-loose-kept`](c11739-premise-rederive-outer-loose-kept/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c11750-cc-one-value-variable-second`](c11750-cc-one-value-variable-second/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11752-hook-one-value-variable-second`](c11752-hook-one-value-variable-second/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11753-bound-pair-written-reversed`](c11753-bound-pair-written-reversed/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11778-premise-rederive-argument-loose-seeded`](c11778-premise-rederive-argument-loose-seeded/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11781-cc-premise-variable-first`](c11781-cc-premise-variable-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11782-cc-premise-variable-second`](c11782-cc-premise-variable-second/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11785-requires-predicate-literal-first`](c11785-requires-predicate-literal-first/end.toml) | `open` | [`kk:t307-req-predicate-at-bool`](../texts/t307-req-predicate-at-bool/entry.toml) | 1 + default |
| [`c11787-entailed-ceil-member-first`](c11787-entailed-ceil-member-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11788-link-premise-variable-second`](c11788-link-premise-variable-second/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11791-in-variable-second-function-unvalued`](c11791-in-variable-second-function-unvalued/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11794-free-premise-variable-second`](c11794-free-premise-variable-second/end.toml) | `open` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 + default |
| [`c11811-ctor-premise-bound-side-first`](c11811-ctor-premise-bound-side-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11812-ctor-premise-bound-side-second`](c11812-ctor-premise-bound-side-second/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11813-ctor-premise-both-bound-written`](c11813-ctor-premise-both-bound-written/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11814-ctor-premise-both-bound-mirrored`](c11814-ctor-premise-both-bound-mirrored/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11818-ensures-literal-first`](c11818-ensures-literal-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 2 |
| [`c11830-premise-literal-fixes-loose-a`](c11830-premise-literal-fixes-loose-a/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11831-premise-literal-fixes-loose-b`](c11831-premise-literal-fixes-loose-b/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11832-premise-literal-fixes-loose-exists-a`](c11832-premise-literal-fixes-loose-exists-a/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11833-premise-literal-fixes-loose-exists-b`](c11833-premise-literal-fixes-loose-exists-b/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11834-premise-literal-fixes-loose-holds`](c11834-premise-literal-fixes-loose-holds/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11835-premise-guard-under-exists-witness`](c11835-premise-guard-under-exists-witness/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11836-premise-equals-fix-loose-same-value-a`](c11836-premise-equals-fix-loose-same-value-a/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11837-premise-equals-fix-loose-same-value-b`](c11837-premise-equals-fix-loose-same-value-b/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11838-premise-literal-equals-fix-loose-same-value`](c11838-premise-literal-equals-fix-loose-same-value/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11839-premise-literal-fixes-loose-under-not-a`](c11839-premise-literal-fixes-loose-under-not-a/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11840-premise-literal-fixes-loose-under-not-b`](c11840-premise-literal-fixes-loose-under-not-b/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c11841-premise-literal-in-exists-scope-unread`](c11841-premise-literal-in-exists-scope-unread/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c12300-nojunk-one-generator-written-twice`](c12300-nojunk-one-generator-written-twice/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12303-nojunk-one-generator-vacuous-binder`](c12303-nojunk-one-generator-vacuous-binder/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12304-apart-operand-written-twice`](c12304-apart-operand-written-twice/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12410-attr-form-equation-owise-payload-twin`](c12410-attr-form-equation-owise-payload-twin/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c12701-onevalue-written-twice-in-or`](c12701-onevalue-written-twice-in-or/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12702-noconfusion-written-twice-in-or`](c12702-noconfusion-written-twice-in-or/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12704-onevalue-alpha-copy-in-and`](c12704-onevalue-alpha-copy-in-and/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12705-onevalue-alpha-copy-in-or`](c12705-onevalue-alpha-copy-in-or/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12711-kind-written-left-implies-fact-doubled`](c12711-kind-written-left-implies-fact-doubled/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12712-kind-written-fact-and-top-second`](c12712-kind-written-fact-and-top-second/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12713-kind-written-fact-and-top-first`](c12713-kind-written-fact-and-top-first/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12714-kind-written-fact-or-bottom-second`](c12714-kind-written-fact-or-bottom-second/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12715-kind-written-fact-or-bottom-first`](c12715-kind-written-fact-or-bottom-first/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12717-nojunk-one-generator-bare`](c12717-nojunk-one-generator-bare/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12718-nojunk-one-generator-binder-bare`](c12718-nojunk-one-generator-binder-bare/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12720-plain-meet-rhs-or-commuted`](c12720-plain-meet-rhs-or-commuted/end.toml) | `finals/open` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 2 + default |
| [`c12721-ensures-conjunct-written-twice`](c12721-ensures-conjunct-written-twice/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 2 |
| [`c12880-priority-on-implies-top-left`](c12880-priority-on-implies-top-left/end.toml) | `unsupported` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12881-priority-on-implies-top-right`](c12881-priority-on-implies-top-right/end.toml) | `unsupported` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12882-owise-on-implies-top-left`](c12882-owise-on-implies-top-left/end.toml) | `unsupported` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12883-priority-on-implies-top-copy-left`](c12883-priority-on-implies-top-copy-left/end.toml) | `unsupported` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12886-priority-on-implies-top-in-argument`](c12886-priority-on-implies-top-in-argument/end.toml) | `unsupported` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12887-priority-on-and-not-bottom-left`](c12887-priority-on-and-not-bottom-left/end.toml) | `unsupported` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c12888-axiom-or-bottom-bottom-nomodel`](c12888-axiom-or-bottom-bottom-nomodel/end.toml) | `nomodel` | [`kk:t840-axiom-denotes-empty-set`](../texts/t840-axiom-denotes-empty-set/entry.toml) | 1 |
| [`c12889-axiom-empty-or-nomodel`](c12889-axiom-empty-or-nomodel/end.toml) | `nomodel` | [`kk:t840-axiom-denotes-empty-set`](../texts/t840-axiom-denotes-empty-set/entry.toml) | 1 |
| [`c12968-kore-lean-t307-mixed-string-true-guard`](c12968-kore-lean-t307-mixed-string-true-guard/end.toml) | `open` | [`kk:t307-req-predicate-at-bool`](../texts/t307-req-predicate-at-bool/entry.toml) | 1 + default |
| [`c12969-kore-lean-t307-implies-top-requires`](c12969-kore-lean-t307-implies-top-requires/end.toml) | `open` | [`kk:t307-req-predicate-at-bool`](../texts/t307-req-predicate-at-bool/entry.toml) | 1 + default |
| [`c12970-kore-lean-t307-conj-reassoc-nested`](c12970-kore-lean-t307-conj-reassoc-nested/end.toml) | `open` | [`kk:t307-req-predicate-at-bool`](../texts/t307-req-predicate-at-bool/entry.toml) | 1 + default |
| [`c12974-kore-lean-t307-alpha-renamed-requires`](c12974-kore-lean-t307-alpha-renamed-requires/end.toml) | `open` | [`kk:t307-req-predicate-at-bool`](../texts/t307-req-predicate-at-bool/entry.toml) | 1 + default |
| [`c17-t07-start-empty`](c17-t07-start-empty/end.toml) | `finals` | [`kk:t128-eq-rhs-bottom`](../texts/t128-eq-rhs-bottom/entry.toml) | 1 |
| [`c1721-kddefgaps-t307-top-at-bool`](c1721-kddefgaps-t307-top-at-bool/end.toml) | `open` | [`kk:t307-req-predicate-at-bool`](../texts/t307-req-predicate-at-bool/entry.toml) | 1 + default |
| [`c1722-kddefgaps-t307-ceil-defined`](c1722-kddefgaps-t307-ceil-defined/end.toml) | `open` | [`kk:t307-req-predicate-at-bool`](../texts/t307-req-predicate-at-bool/entry.toml) | 1 + default |
| [`c18-undefined-premise`](c18-undefined-premise/end.toml) | `finals` | [`kk:t128-eq-rhs-bottom`](../texts/t128-eq-rhs-bottom/entry.toml) | 1 |
| [`c187-setvar-rule`](c187-setvar-rule/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c2092-nonground-start-steps`](c2092-nonground-start-steps/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c2093-nonground-verdict-varies`](c2093-nonground-verdict-varies/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c2094-nonground-cycle-hooked-sort`](c2094-nonground-cycle-hooked-sort/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c2175-nonground-t03-empty-next`](c2175-nonground-t03-empty-next/end.toml) | `finals/open` | [`kk:t127-rule-rhs-bottom`](../texts/t127-rule-rhs-bottom/entry.toml) | 2 + default |
| [`c2183-nonground-successor-holds-var`](c2183-nonground-successor-holds-var/end.toml) | `finals/open` | [`kk:t127-rule-rhs-bottom`](../texts/t127-rule-rhs-bottom/entry.toml) | 2 + default |
| [`c2184-nonground-t711-inj-hooked-sort`](c2184-nonground-t711-inj-hooked-sort/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c2252-finfollow2-cycle-hooked-identity`](c2252-finfollow2-cycle-hooked-identity/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c2278-kdside1-t234-lhs-ceil-defined`](c2278-kdside1-t234-lhs-ceil-defined/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c3066-kdside2-t234-inner-ceil-defined`](c3066-kdside2-t234-inner-ceil-defined/end.toml) | `finals` | [`kk:t234-lhs-and-pred`](../texts/t234-lhs-and-pred/entry.toml) | 1 |
| [`c3067-kdside2-t234-inner-ceil-undefined`](c3067-kdside2-t234-inner-ceil-undefined/end.toml) | `finals` | [`kk:t234-lhs-and-pred`](../texts/t234-lhs-and-pred/entry.toml) | 1 |
| [`c3068-kdside2-t745-lhs-or-not`](c3068-kdside2-t745-lhs-or-not/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c3069-kdside2-t746-lhs-nested-and`](c3069-kdside2-t746-lhs-nested-and/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c3460-nonground-final-holds-start-var`](c3460-nonground-final-holds-start-var/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c3461-nonground-start-is-final`](c3461-nonground-start-is-final/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c3462-nonground-final-two-start-vars`](c3462-nonground-final-two-start-vars/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c3571-condnfnarrow-nojunk-no-base-nomodel`](c3571-condnfnarrow-nojunk-no-base-nomodel/end.toml) | `nomodel` | [`kk:t840-axiom-denotes-empty-set`](../texts/t840-axiom-denotes-empty-set/entry.toml) | 1 |
| [`c3622-rename3-exists-witness-premise`](c3622-rename3-exists-witness-premise/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c3623-rename3-connective-eq-rhs`](c3623-rename3-connective-eq-rhs/end.toml) | `finals` | [`kk:t312-eq-exists-unconfined`](../texts/t312-eq-exists-unconfined/entry.toml) | 1 |
| [`c400-setvar-lhs-guard`](c400-setvar-lhs-guard/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c401-setvar-lhs-near-miss`](c401-setvar-lhs-near-miss/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c402-setvar-rhs-both-sides`](c402-setvar-rhs-both-sides/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c4020-smalli3-nu-identity-premise`](c4020-smalli3-nu-identity-premise/end.toml) | `finals` | [`kk:t690-mu-nu-meaning`](../texts/t690-mu-nu-meaning/entry.toml) | 1 |
| [`c4021-smalli3-mu-identity-premise`](c4021-smalli3-mu-identity-premise/end.toml) | `finals` | [`kk:t690-mu-nu-meaning`](../texts/t690-mu-nu-meaning/entry.toml) | 1 |
| [`c4023-smalli3-mu-axiom-no-model`](c4023-smalli3-mu-axiom-no-model/end.toml) | `nomodel` | [`kk:t840-axiom-denotes-empty-set`](../texts/t840-axiom-denotes-empty-set/entry.toml) | 1 |
| [`c4024-smalli3-bottom-axiom-no-model`](c4024-smalli3-bottom-axiom-no-model/end.toml) | `nomodel` | [`kk:t840-axiom-denotes-empty-set`](../texts/t840-axiom-denotes-empty-set/entry.toml) | 1 |
| [`c403-setvar-rhs-only`](c403-setvar-rhs-only/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c404-setvar-lhs-under-symbol`](c404-setvar-lhs-under-symbol/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c4311-modelfirst-ng-start-bottom-axiom-nomodel`](c4311-modelfirst-ng-start-bottom-axiom-nomodel/end.toml) | `nomodel` | [`kk:t840-axiom-denotes-empty-set`](../texts/t840-axiom-denotes-empty-set/entry.toml) | 1 |
| [`c4485-unstg1-nojunk-empty-step-nomodel`](c4485-unstg1-nojunk-empty-step-nomodel/end.toml) | `nomodel` | [`kk:t840-axiom-denotes-empty-set`](../texts/t840-axiom-denotes-empty-set/entry.toml) | 1 |
| [`c450-lhsand-terms-step`](c450-lhsand-terms-step/end.toml) | `finals` | [`kk:t234-lhs-and-pred`](../texts/t234-lhs-and-pred/entry.toml) | 1 |
| [`c451-lhsand-operand-apart`](c451-lhsand-operand-apart/end.toml) | `finals` | [`kk:t234-lhs-and-pred`](../texts/t234-lhs-and-pred/entry.toml) | 1 |
| [`c452-lhsand-shared-apart`](c452-lhsand-shared-apart/end.toml) | `finals` | [`kk:t234-lhs-and-pred`](../texts/t234-lhs-and-pred/entry.toml) | 1 |
| [`c4592-njalone2-inner-exists-nomodel`](c4592-njalone2-inner-exists-nomodel/end.toml) | `nomodel` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c4593-njalone2-read-exists-nomodel`](c4593-njalone2-read-exists-nomodel/end.toml) | `nomodel` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c4660-singlewit-read-exists-nomodel`](c4660-singlewit-read-exists-nomodel/end.toml) | `nomodel` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c4661-singlewit-multisort-read-exists-nomodel`](c4661-singlewit-multisort-read-exists-nomodel/end.toml) | `nomodel` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c4720-wtfamkill-ctor-eq-premise-exists-nomodel`](c4720-wtfamkill-ctor-eq-premise-exists-nomodel/end.toml) | `nomodel` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c4735-totalfix4k-nojunk-rebound-binder-value`](c4735-totalfix4k-nojunk-rebound-binder-value/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c4871-c10reads-self-in-exists-nomodel`](c4871-c10reads-self-in-exists-nomodel/end.toml) | `nomodel` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c4960-njkill-count-world-apart-nomodel`](c4960-njkill-count-world-apart-nomodel/end.toml) | `nomodel` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c4961-njkill-reads-exists-apart-nomodel`](c4961-njkill-reads-exists-apart-nomodel/end.toml) | `nomodel` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c5620-bindrefine-req-holds-after-empty`](c5620-bindrefine-req-holds-after-empty/end.toml) | `finals/open` | [`kk:t127-rule-rhs-bottom`](../texts/t127-rule-rhs-bottom/entry.toml) | 2 + default |
| [`c5670-p3cut4-gen-self-in-exists`](c5670-p3cut4-gen-self-in-exists/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c6312-survkill-t746-in-same-term-held-dv`](c6312-survkill-t746-in-same-term-held-dv/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c6314-survkill-t11-negated-free-variable`](c6314-survkill-t11-negated-free-variable/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c652-setvar-lhs-negative`](c652-setvar-lhs-negative/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c653-setvar-lhs-symbol-guard`](c653-setvar-lhs-symbol-guard/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c6910-eqwit-exists-not-outer-witness`](c6910-eqwit-exists-not-outer-witness/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6911-eqwit-exists-conjunct-witnesses-apart`](c6911-eqwit-exists-conjunct-witnesses-apart/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6912-eqwit-exists-deferred-equality-a`](c6912-eqwit-exists-deferred-equality-a/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6913-eqwit-exists-deferred-equality-b`](c6913-eqwit-exists-deferred-equality-b/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6914-eqwit-rhs-exists-not-witness`](c6914-eqwit-rhs-exists-not-witness/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6915-eqwit-exists-or-witnesses-apart`](c6915-eqwit-exists-or-witnesses-apart/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6916-eqwit-exists-unvalued-pair-a`](c6916-eqwit-exists-unvalued-pair-a/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6917-eqwit-exists-unvalued-pair-b`](c6917-eqwit-exists-unvalued-pair-b/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6918-eqwit-exists-sibling-binders-one-name`](c6918-eqwit-exists-sibling-binders-one-name/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6921-eqwit2-free-variable-across-merged-scope`](c6921-eqwit2-free-variable-across-merged-scope/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c6922-eqwit2-guarded-singleton-equals-bottom`](c6922-eqwit2-guarded-singleton-equals-bottom/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c6923-eqwit2-sibling-binders-witness-first`](c6923-eqwit2-sibling-binders-witness-first/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6924-eqwit2-sibling-binders-witness-second`](c6924-eqwit2-sibling-binders-witness-second/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6925-eqwit2-shadowed-loose-argument`](c6925-eqwit2-shadowed-loose-argument/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6926-eqwit2-shadowed-loose-argument-twin`](c6926-eqwit2-shadowed-loose-argument-twin/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c6927-eqwit2-loose-then-exact-binding`](c6927-eqwit2-loose-then-exact-binding/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c6928-eqwit2-exact-then-loose-binding`](c6928-eqwit2-exact-then-loose-binding/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c703-rhs-bottom-blocks`](c703-rhs-bottom-blocks/end.toml) | `open` | [`kk:t127-rule-rhs-bottom`](../texts/t127-rule-rhs-bottom/entry.toml) | 1 + default |
| [`c705-lhs-top-step`](c705-lhs-top-step/end.toml) | `finals` | [`kk:t124-rule-lhs-top`](../texts/t124-rule-lhs-top/entry.toml) | 1 |
| [`c706-lhs-top-and-apart`](c706-lhs-top-and-apart/end.toml) | `finals` | [`kk:t124-rule-lhs-top`](../texts/t124-rule-lhs-top/entry.toml) | 1 |
| [`c707-req-true-applies`](c707-req-true-applies/end.toml) | `finals` | [`kk:t234-lhs-and-pred`](../texts/t234-lhs-and-pred/entry.toml) | 1 |
| [`c712-req-judged-after-empty`](c712-req-judged-after-empty/end.toml) | `finals/open` | [`kk:t127-rule-rhs-bottom`](../texts/t127-rule-rhs-bottom/entry.toml) | 2 + default |
| [`c7322-readord-two-covers-short-first`](c7322-readord-two-covers-short-first/end.toml) | `finals` | [`kk:t839-rewrite-right-only-variable`](../texts/t839-rewrite-right-only-variable/entry.toml) | 1 |
| [`c7323-readord-two-covers-long-first`](c7323-readord-two-covers-long-first/end.toml) | `finals` | [`kk:t839-rewrite-right-only-variable`](../texts/t839-rewrite-right-only-variable/entry.toml) | 1 |
| [`c7324-readord2-exists-two-ceils-flat`](c7324-readord2-exists-two-ceils-flat/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c7325-readord2-exists-two-ceils-nested`](c7325-readord2-exists-two-ceils-nested/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7600-endkind-und-setvar-hooked-sort`](c7600-endkind-und-setvar-hooked-sort/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c7608-eqend-setvar-int-to-bool`](c7608-eqend-setvar-int-to-bool/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c7674-endkind2-eq-top-union-value`](c7674-endkind2-eq-top-union-value/end.toml) | `finals` | [`kk:t124-rule-lhs-top`](../texts/t124-rule-lhs-top/entry.toml) | 1 |
| [`c7677-eqend-union-blocks-later`](c7677-eqend-union-blocks-later/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7680-endkind3-t409-conditioned-final-empty`](c7680-endkind3-t409-conditioned-final-empty/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c7687-endkind4-and-three-operands`](c7687-endkind4-and-three-operands/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7701-eqprio2-arg-and-nested`](c7701-eqprio2-arg-and-nested/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7702-eqprio2-arg-and-flat`](c7702-eqprio2-arg-and-flat/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7703-eqprio2-two-stops-exists-first`](c7703-eqprio2-two-stops-exists-first/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c7704-eqprio2-two-stops-free-first`](c7704-eqprio2-two-stops-free-first/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c7707-eqprio2-witness-under-negation-sibling`](c7707-eqprio2-witness-under-negation-sibling/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7742-naming-r4name03-premise-binder-y`](c7742-naming-r4name03-premise-binder-y/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c7743-naming-r4name03-premise-binder-shadows`](c7743-naming-r4name03-premise-binder-shadows/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c7789-eqend-cycle-negative`](c7789-eqend-cycle-negative/end.toml) | `finals` | [`kk:t128-eq-rhs-bottom`](../texts/t128-eq-rhs-bottom/entry.toml) | 1 |
| [`c7791-eqprio3-restriction-recurs-larger-arg`](c7791-eqprio3-restriction-recurs-larger-arg/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7792-eqprio3-arg-and-below-symbol-nested`](c7792-eqprio3-arg-and-below-symbol-nested/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7793-eqprio3-arg-and-below-symbol-flat`](c7793-eqprio3-arg-and-below-symbol-flat/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7794-eqprio3-sibling-arg-and-nested`](c7794-eqprio3-sibling-arg-and-nested/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7795-eqprio3-sibling-arg-and-flat`](c7795-eqprio3-sibling-arg-and-flat/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7800-eqprio3-kept-equality-flat-arg-nested`](c7800-eqprio3-kept-equality-flat-arg-nested/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7801-eqprio3-kept-equality-flat-arg-flat`](c7801-eqprio3-kept-equality-flat-arg-flat/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7802-eqprio3-two-needs-residual-first`](c7802-eqprio3-two-needs-residual-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c7803-eqprio3-two-needs-meet-first`](c7803-eqprio3-two-needs-meet-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c7937-endkind5-or-three-operands`](c7937-endkind5-or-three-operands/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c7938-endkind5-shadowed-argument`](c7938-endkind5-shadowed-argument/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c8064-ctlland-t750-witness-equals-fails-taken`](c8064-ctlland-t750-witness-equals-fails-taken/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c8180-eqprio4-premise-cycle`](c8180-eqprio4-premise-cycle/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c8181-eqprio4-siblings-residual-first`](c8181-eqprio4-siblings-residual-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c8182-eqprio4-siblings-meet-first`](c8182-eqprio4-siblings-meet-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c8183-eqprio4-disjunction-residual-first`](c8183-eqprio4-disjunction-residual-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c8184-eqprio4-disjunction-meet-first`](c8184-eqprio4-disjunction-meet-first/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c8185-eqprio4-intersection-binary`](c8185-eqprio4-intersection-binary/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c8186-eqprio4-intersection-unary`](c8186-eqprio4-intersection-unary/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 |
| [`c8240-r9inj-singleton-over-make`](c8240-r9inj-singleton-over-make/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c8511-burneq-witness-shared`](c8511-burneq-witness-shared/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c8516-burneq-negative-witness`](c8516-burneq-negative-witness/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c8666-burn-coll-membership-loop`](c8666-burn-coll-membership-loop/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c8667-burn-coll-membership-only`](c8667-burn-coll-membership-only/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c9136-normread3-set-last`](c9136-normread3-set-last/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c9137-normread3-set-first`](c9137-normread3-set-first/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c9138-normread3-set-unit`](c9138-normread3-set-unit/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c9200-r13sound-set-image`](c9200-r13sound-set-image/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c9201-r13sound-set-singleton`](c9201-r13sound-set-singleton/end.toml) | `open` | [`kk:t411-rewrite-free-set-variable`](../texts/t411-rewrite-free-set-variable/entry.toml) | 1 + default |
| [`c9455-duplicate-equations-reprinted`](c9455-duplicate-equations-reprinted/end.toml) | `finals` | [`kk:t745-propositional-connectives-quantifiers`](../texts/t745-propositional-connectives-quantifiers/entry.toml) | 1 + default |
| [`c9460-growing-rule-free-variable`](c9460-growing-rule-free-variable/end.toml) | `finals` | [`kk:t750-element-variable`](../texts/t750-element-variable/entry.toml) | 1 |
| [`c9568-rule-requires-orelse-undefined-operand`](c9568-rule-requires-orelse-undefined-operand/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c9569-rule-requires-not-andthen-undefined-operand`](c9569-rule-requires-not-andthen-undefined-operand/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c9570-equation-requires-orelse-undefined-beside-owise`](c9570-equation-requires-orelse-undefined-beside-owise/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c9575-rule-requires-andthen-equals-false-undefined-operand`](c9575-rule-requires-andthen-equals-false-undefined-operand/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |
| [`c9666-overload-axiom-and-top-commuted-function-value`](c9666-overload-axiom-and-top-commuted-function-value/end.toml) | `finals` | [`kk:t746-definedness-equality-membership`](../texts/t746-definedness-equality-membership/entry.toml) | 1 |

</details>

## equations

_215 controls._

<details>
<summary>Show all 215 `equations` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c10305-cc-merged-implies-equation-inside`](c10305-cc-merged-implies-equation-inside/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c10655-t193-list-unit-right-reflexive-kept-applied`](c10655-t193-list-unit-right-reflexive-kept-applied/end.toml) | `finals` | [`kk:t193-hook-eq-user`](../texts/t193-hook-eq-user/entry.toml) | 1 |
| [`c10656-t193-list-unit-left-reflexive-kept-applied`](c10656-t193-list-unit-left-reflexive-kept-applied/end.toml) | `finals` | [`kk:t193-hook-eq-user`](../texts/t193-hook-eq-user/entry.toml) | 1 |
| [`c10704-owedfix-t11-ctor-arg-bottom`](c10704-owedfix-t11-ctor-arg-bottom/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c10709-owedfix-kind-written-left-implies-nomodel`](c10709-owedfix-kind-written-left-implies-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c10751-pigeonhole-function-constants`](c10751-pigeonhole-function-constants/end.toml) | `finals` | [`kk:t13-fn-no-equation`](../texts/t13-fn-no-equation/entry.toml) | 1 |
| [`c10805-held-dv-sibling-partial-function-head`](c10805-held-dv-sibling-partial-function-head/end.toml) | `open` | [`kk:t244-eq-many-valued-no-functional`](../texts/t244-eq-many-valued-no-functional/entry.toml) | 1 + default |
| [`c10852-conjread-conjunct-beside-owise`](c10852-conjread-conjunct-beside-owise/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c10859-conjread-part-beside-premise-part`](c10859-conjread-part-beside-premise-part/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c10860-conjread-conjunct-beside-premise-conjunct`](c10860-conjread-conjunct-beside-premise-conjunct/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c10870-lhs-function-constant-pigeonhole`](c10870-lhs-function-constant-pigeonhole/end.toml) | `finals` | [`kk:t13-fn-no-equation`](../texts/t13-fn-no-equation/entry.toml) | 1 |
| [`c10871-lhs-function-constant-same-term`](c10871-lhs-function-constant-same-term/end.toml) | `finals` | [`kk:t13-fn-no-equation`](../texts/t13-fn-no-equation/entry.toml) | 1 |
| [`c10875-lhs-function-constant-against-literal`](c10875-lhs-function-constant-against-literal/end.toml) | `finals` | [`kk:t13-fn-no-equation`](../texts/t13-fn-no-equation/entry.toml) | 1 |
| [`c10878-lhs-function-constant-at-top`](c10878-lhs-function-constant-at-top/end.toml) | `finals` | [`kk:t13-fn-no-equation`](../texts/t13-fn-no-equation/entry.toml) | 1 |
| [`c10967-retryprem-lower-number-premise-witnessed`](c10967-retryprem-lower-number-premise-witnessed/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c10970-retryprem-negated-conjunction-unbound`](c10970-retryprem-negated-conjunction-unbound/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c10975-retryprem-premise-term-evaluated`](c10975-retryprem-premise-term-evaluated/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c11104-equation-argument-derived-value`](c11104-equation-argument-derived-value/end.toml) | `finals` | [`kk:t244-eq-many-valued-no-functional`](../texts/t244-eq-many-valued-no-functional/entry.toml) | 1 |
| [`c11468-attr-form-claim-sort-parameter`](c11468-attr-form-claim-sort-parameter/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c11721-premise-loose-then-one-way-rename-b`](c11721-premise-loose-then-one-way-rename-b/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c11722-premise-loose-then-one-way-rename-c`](c11722-premise-loose-then-one-way-rename-c/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c11723-premise-loose-then-one-way-rename-d`](c11723-premise-loose-then-one-way-rename-d/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c11724-premise-loose-then-one-way-rename-e`](c11724-premise-loose-then-one-way-rename-e/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c11725-premise-loose-then-one-way-rename-f`](c11725-premise-loose-then-one-way-rename-f/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c11734-premise-collection-frame-argument-pattern`](c11734-premise-collection-frame-argument-pattern/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c11738-premise-rederive-argument-loose-kept`](c11738-premise-rederive-argument-loose-kept/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c11790-in-variable-first-function-unvalued`](c11790-in-variable-first-function-unvalued/end.toml) | `finals` | [`kk:t244-eq-many-valued-no-functional`](../texts/t244-eq-many-valued-no-functional/entry.toml) | 1 |
| [`c11793-free-premise-variable-first`](c11793-free-premise-variable-first/end.toml) | `open` | [`kk:t13-fn-no-equation`](../texts/t13-fn-no-equation/entry.toml) | 1 + default |
| [`c12405-attr-form-claim-string-not-numeral`](c12405-attr-form-claim-string-not-numeral/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c1255-kdt244step-fn-equated-anywhere-total`](c1255-kdt244step-fn-equated-anywhere-total/end.toml) | `open` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 + default |
| [`c12709-numbered-equation-written-twice-in-or`](c12709-numbered-equation-written-twice-in-or/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c12710-numbered-equation-written-twice-in-and`](c12710-numbered-equation-written-twice-in-and/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c128-t409-nomodel-one-id`](c128-t409-nomodel-one-id/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c1284-iteinst-false-sentence-kept`](c1284-iteinst-false-sentence-kept/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c1285-iteinst-untaken-branch-no-value`](c1285-iteinst-untaken-branch-no-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c12864-tie-written-apart-beside-constructor-attribute`](c12864-tie-written-apart-beside-constructor-attribute/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c1289-kdeqoff-hook-eq-hook-only-g`](c1289-kdeqoff-hook-eq-hook-only-g/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c1290-kdeqoff-hook-eq-false-unapplied`](c1290-kdeqoff-hook-eq-false-unapplied/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c136-kd4-t13-uninspected`](c136-kd4-t13-uninspected/end.toml) | `finals` | [`kk:t13-fn-no-equation`](../texts/t13-fn-no-equation/entry.toml) | 1 + default |
| [`c180-tie-empty-beside-value`](c180-tie-empty-beside-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c1810-kdoverload-t330-capgas-overload`](c1810-kdoverload-t330-capgas-overload/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c1811-kdoverload-t330-capn-not-redefined`](c1811-kdoverload-t330-capn-not-redefined/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c1812-kdoverload-t330-capgas-uncovered`](c1812-kdoverload-t330-capgas-uncovered/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c1840-hookeqb-t340-bool-eq-false`](c1840-hookeqb-t340-bool-eq-false/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c188-t409-rule-nomodel-one-class`](c188-t409-rule-nomodel-one-class/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c2069-kreadctor7-t12-premise-no-model`](c2069-kreadctor7-t12-premise-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c22-bare-equals-conflict`](c22-bare-equals-conflict/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c2205-worseev-t340-nomodel-beside-ticket`](c2205-worseev-t340-nomodel-beside-ticket/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c248-collslice-list-hook-eq`](c248-collslice-list-hook-eq/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c26-t14-inspected`](c26-t14-inspected/end.toml) | `finals` | [`kk:t14-total-no-equation`](../texts/t14-total-no-equation/entry.toml) | 1 |
| [`c3421-hookeq1-t340-int-ground-false`](c3421-hookeq1-t340-int-ground-false/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c3422-hookeq1-t340-int-le-ground-false`](c3422-hookeq1-t340-int-le-ground-false/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c3573-condnfnarrow2-nojunk-three-apart-nomodel`](c3573-condnfnarrow2-nojunk-three-apart-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c3620-rename2-unbound-var-eq-rhs`](c3620-rename2-unbound-var-eq-rhs/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c3621-rename2-setvar-eq-arg`](c3621-rename2-setvar-eq-arg/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c380-ovl-covered-lower`](c380-ovl-covered-lower/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c381-ovl-uncovered-ticket`](c381-ovl-uncovered-ticket/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c3950-hookeq2-t340-undecided-hook-equated`](c3950-hookeq2-t340-undecided-hook-equated/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c3951-hookeq3-t340-int-witness-past-samples`](c3951-hookeq3-t340-int-witness-past-samples/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c3952-hookeqset-t35-set-ground-overlap`](c3952-hookeqset-t35-set-ground-overlap/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c3954-hooksup2-t31-div-zero-unapplied`](c3954-hooksup2-t31-div-zero-unapplied/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c3955-hooksup3-hook-eq-unread-hook-equated`](c3955-hooksup3-hook-eq-unread-hook-equated/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c3956-hooksup3-t340-max-witness-past-samples`](c3956-hooksup3-t340-max-witness-past-samples/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c3981-condnfgaps-nojunk-exists-inst-nomodel`](c3981-condnfgaps-nojunk-exists-inst-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c3982-condnfgaps-ng-nojunk-three-apart-nomodel`](c3982-condnfgaps-ng-nojunk-three-apart-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c3983-condnfgaps-ng-nojunk-exists-inst-nomodel`](c3983-condnfgaps-ng-nojunk-exists-inst-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4053-audit4-t340-bool-eq-false-unapplied`](c4053-audit4-t340-bool-eq-false-unapplied/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c4134-keysorder5-two-injections-overload`](c4134-keysorder5-two-injections-overload/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4135-keysorder6-inj2-term-inj-rule`](c4135-keysorder6-inj2-term-inj-rule/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4136-keysorder6-ovldown-inj2`](c4136-keysorder6-ovldown-inj2/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4142-readand-audit4-implies-and-top`](c4142-readand-audit4-implies-and-top/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4143-readand-audit4-implies-and-top-mirrored`](c4143-readand-audit4-implies-and-top-mirrored/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4144-unreadeq-forall-mirror-beside-equation`](c4144-unreadeq-forall-mirror-beside-equation/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4145-unreadeq2-forall-closure-premise`](c4145-unreadeq2-forall-closure-premise/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4146-unreadeq2-left-and-top-premise`](c4146-unreadeq2-left-and-top-premise/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4147-unreadeq2-and-top-body-premise`](c4147-unreadeq2-and-top-body-premise/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4148-unreadeq2-audit4-premise-no-model`](c4148-unreadeq2-audit4-premise-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4180-nomodelset2-t836-tie-nonexec-axiom`](c4180-nomodelset2-t836-tie-nonexec-axiom/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4181-nomodelset2-t836-tie-simplification-claim`](c4181-nomodelset2-t836-tie-simplification-claim/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c4190-condnfinj-nojunk-inj-equation-nomodel`](c4190-condnfinj-nojunk-inj-equation-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4210-h2none-t31-div-zero-written-one-value`](c4210-h2none-t31-div-zero-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4211-h2none-t200-shr-negative-written-one-value`](c4211-h2none-t200-shr-negative-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4212-h2none-t200-log2-zero-written-one-value`](c4212-h2none-t200-log2-zero-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4213-h2none-t201-bitrange-negative-written-one-value`](c4213-h2none-t201-bitrange-negative-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4214-h2none-t201-sext-zero-length-written-one-value`](c4214-h2none-t201-sext-zero-length-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4215-h2none-t203-powmod-zero-written-one-value`](c4215-h2none-t203-powmod-zero-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4217-h2none-t208-powmod-negative-written-one-value`](c4217-h2none-t208-powmod-negative-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4230-condnfdecide-one-elem-collapse-nomodel`](c4230-condnfdecide-one-elem-collapse-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4241-h2none3-t466-string2int-off-syntax-written-one-value`](c4241-h2none3-t466-string2int-off-syntax-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4242-h2none3-t177-bytes-get-past-end-written-one-value`](c4242-h2none3-t177-bytes-get-past-end-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4244-h2none4-t173-string2base-radix-written-one-value`](c4244-h2none4-t173-string2base-radix-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4245-h2none4-t541-decode-ill-formed-written-one-value`](c4245-h2none4-t541-decode-ill-formed-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4246-h2none5-t181-pad-negative-length-written-one-value`](c4246-h2none5-t181-pad-negative-length-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4247-h2none5-t447-replaceat-negative-start-written-one-value`](c4247-h2none5-t447-replaceat-negative-start-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4256-h2none5-t542-decode-partial-written-one-value`](c4256-h2none5-t542-decode-partial-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4257-h2none6-t36-map-concat-shared-written-one-value`](c4257-h2none6-t36-map-concat-shared-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4310-wholeunion-nojunk-and-bound-nomodel`](c4310-wholeunion-nojunk-and-bound-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4340-ctorprem-unread-not-premise-no-model`](c4340-ctorprem-unread-not-premise-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4342-ctorprem2-and-fails-beside-no-model`](c4342-ctorprem2-and-fails-beside-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4343-ctorprem2-or-holds-beside-no-model`](c4343-ctorprem2-or-holds-beside-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4344-ctorprem2-empty-arg-beside-no-model`](c4344-ctorprem2-empty-arg-beside-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4345-ctorprem2-audit4-ctor-equation-no-model`](c4345-ctorprem2-audit4-ctor-equation-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4346-ctorprem2-and-top-ctor-equation-no-model`](c4346-ctorprem2-and-top-ctor-equation-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4380-ctorprem3-unread-ctor-equation-no-model`](c4380-ctorprem3-unread-ctor-equation-no-model/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4382-ctorprem4-nojunk-omits-ctor-nomodel`](c4382-ctorprem4-nojunk-omits-ctor-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4452-setvar-eq-empty-unapplied`](c4452-setvar-eq-empty-unapplied/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4486-unstg1-nojunk-apart-term-step-nomodel`](c4486-unstg1-nojunk-apart-term-step-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4501-t30c-set-void-argument-nomodel`](c4501-t30c-set-void-argument-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4512-injguard-ctor-eqs-injective-nomodel`](c4512-injguard-ctor-eqs-injective-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4514-t330fix2-t197-written-noconf-nomodel`](c4514-t330fix2-t197-written-noconf-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4537-t197written-noval-t397-open`](c4537-t197written-noval-t397-open/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4540-wholeinj-ctor-eqs-injective-unapplied-nomodel`](c4540-wholeinj-ctor-eqs-injective-unapplied-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4545-wholeinj-point-unreached-nomodel`](c4545-wholeinj-point-unreached-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4564-gateread2-t421-next-into-empty-nomodel`](c4564-gateread2-t421-next-into-empty-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4603-hookkept-t398-sub-assoc-nomodel`](c4603-hookkept-t398-sub-assoc-nomodel/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c4604-hookkept-false-ne-lemma-nomodel`](c4604-hookkept-false-ne-lemma-nomodel/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c4682-hookreadb-t340-bitrange-ground-false`](c4682-hookreadb-t340-bitrange-ground-false/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c4683-hookreadb-t340-sext-ground-false`](c4683-hookreadb-t340-sext-ground-false/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c4684-hookreadb2-t201-bitrange-out-of-range-written`](c4684-hookreadb2-t201-bitrange-out-of-range-written/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c4685-keqread-t340-keq-ground-false`](c4685-keqread-t340-keq-ground-false/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c4690-nextkill-t836-next-into-empty-start-apart`](c4690-nextkill-t836-next-into-empty-start-apart/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4692-nextkill-t836-next-into-equation-empty`](c4692-nextkill-t836-next-into-equation-empty/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4830-whole836-empty-unapplied-nomodel`](c4830-whole836-empty-unapplied-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4850-fnmeet-ctor-values-unapplied-nomodel`](c4850-fnmeet-ctor-values-unapplied-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4883-njinit-unknown-value-nomodel`](c4883-njinit-unknown-value-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4912-fnmeet2-gap-x-sx-nomodel`](c4912-fnmeet2-gap-x-sx-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4931-wholeinjae-rhs-noconf-binder-nomodel`](c4931-wholeinjae-rhs-noconf-binder-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4948-ovlfix-everyf2-general-least-nomodel`](c4948-ovlfix-everyf2-general-least-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4982-wholeinja-rhs-apart-partner-equated-nomodel`](c4982-wholeinja-rhs-apart-partner-equated-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4983-wholeinja-rhs-apart-partner-chain-nomodel`](c4983-wholeinja-rhs-apart-partner-chain-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c4986-wholeinja2-rhs-apart-partner-nojunk-nomodel`](c4986-wholeinja2-rhs-apart-partner-nojunk-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5001-krustport-written-comm-meets-noconf-nomodel`](c5001-krustport-written-comm-meets-noconf-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5002-krustport-written-assoc-meets-noconf-nomodel`](c5002-krustport-written-assoc-meets-noconf-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5003-krustport-written-idem-meets-apart-nomodel`](c5003-krustport-written-idem-meets-apart-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5007-krustport-written-comm-at-ctor-noconf-nomodel`](c5007-krustport-written-comm-at-ctor-noconf-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5042-convlaw3-written-idem-unvalued-t836-only`](c5042-convlaw3-written-idem-unvalued-t836-only/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5170-lawprobe-comm-written-function-eq-apart-nomodel`](c5170-lawprobe-comm-written-function-eq-apart-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5178-lawprobe2-comm-written-ctor-function-eq-apart-nomodel`](c5178-lawprobe2-comm-written-ctor-function-eq-apart-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5192-lawfix2-written-var-eq-written-apart-nomodel`](c5192-lawfix2-written-var-eq-written-apart-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5223-coverage-nojunk-fn-empty-at-function-arg`](c5223-coverage-nojunk-fn-empty-at-function-arg/end.toml) | `open` | [`kk:t14-total-no-equation`](../texts/t14-total-no-equation/entry.toml) | 1 + default |
| [`c5240-survkill-lawfix2-written-var-eq-written-apart-rule-off-c-nomodel`](c5240-survkill-lawfix2-written-var-eq-written-apart-rule-off-c-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5270-tieprobe-and-axiom-via-eq-nomodel`](c5270-tieprobe-and-axiom-via-eq-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5271-tieprobe-ceil-and-via-eq-nomodel`](c5271-tieprobe-ceil-and-via-eq-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5272-tieprobe-in-via-eq-nomodel`](c5272-tieprobe-in-via-eq-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5273-tieprobe-floor-and-via-eq-nomodel`](c5273-tieprobe-floor-and-via-eq-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5274-tieprobe-implies-in-via-eq-nomodel`](c5274-tieprobe-implies-in-via-eq-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5275-tieprobe-implies-ceil-via-eq-nomodel`](c5275-tieprobe-implies-ceil-via-eq-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5276-tieprobe-klop-nonlinear-tie-rewrite-nomodel`](c5276-tieprobe-klop-nonlinear-tie-rewrite-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5406-t396nj2-written-nojunk-fn-apart-t836`](c5406-t396nj2-written-nojunk-fn-apart-t836/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5442-kdhooktotal2-t836-ceil-domain-functional-head`](c5442-kdhooktotal2-t836-ceil-domain-functional-head/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5641-n2gap-no-evaluators-equation`](c5641-n2gap-no-evaluators-equation/end.toml) | `finals` | [`kk:t10-fn-innermost`](../texts/t10-fn-innermost/entry.toml) | 1 |
| [`c5646-n2gap2-metadata-attributes-no-fact`](c5646-n2gap2-metadata-attributes-no-fact/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c5647-n2gap2-metadata-attributes-twin`](c5647-n2gap2-metadata-attributes-twin/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c5671-p3cut4-gen-dv-plain`](c5671-p3cut4-gen-dv-plain/end.toml) | `finals` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5904-krules-t35-set-concat-shared-written-one-value`](c5904-krules-t35-set-concat-shared-written-one-value/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c5906-krules2-t13-walked-link-one-value`](c5906-krules2-t13-walked-link-one-value/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c6288-k224d-nojunk-unlisted-symbol-nomodel`](c6288-k224d-nojunk-unlisted-symbol-nomodel/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c6300-survkill-t13-link-cut-context-inside`](c6300-survkill-t13-link-cut-context-inside/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c641-ovl-covered-down`](c641-ovl-covered-down/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c6500-c11land-t13-unwalked-link-two-keys`](c6500-c11land-t13-unwalked-link-two-keys/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c6800-acread-t340-bitrange-ground-false-ac`](c6800-acread-t340-bitrange-ground-false-ac/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c6801-acread-t340-keq-ground-false-ac`](c6801-acread-t340-keq-ground-false-ac/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c6919-eqwit2-free-variable-two-disjunctions`](c6919-eqwit2-free-variable-two-disjunctions/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c6920-eqwit2-free-variable-two-disjunctions-twin`](c6920-eqwit2-free-variable-two-disjunctions-twin/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c71-nomodel-one-id`](c71-nomodel-one-id/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c7126-keeps2-simplification-nojunk-not-coverage`](c7126-keeps2-simplification-nojunk-not-coverage/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c7135-readord3-claim-subsort-no-link`](c7135-readord3-claim-subsort-no-link/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c7300-readord-claim-generator-first`](c7300-readord-claim-generator-first/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c7301-readord-claim-generator-last`](c7301-readord-claim-generator-last/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c7314-readord-tie-literals-first`](c7314-readord-tie-literals-first/end.toml) | `nomodel` | [`kk:t244-eq-many-valued-no-functional`](../texts/t244-eq-many-valued-no-functional/entry.toml) | 1 |
| [`c7315-readord-tie-literal-last`](c7315-readord-tie-literal-last/end.toml) | `nomodel` | [`kk:t244-eq-many-valued-no-functional`](../texts/t244-eq-many-valued-no-functional/entry.toml) | 1 |
| [`c7316-readord-tie-apart-first`](c7316-readord-tie-apart-first/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c7317-readord-tie-apart-split`](c7317-readord-tie-apart-split/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c7320-readord-poly-top`](c7320-readord-poly-top/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c7321-readord-poly-top-top`](c7321-readord-poly-top-top/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c7330-readord3-top-claim-setvar`](c7330-readord3-top-claim-setvar/end.toml) | `open` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 + default |
| [`c7331-readord3-dv-claim-second-equation`](c7331-readord3-dv-claim-second-equation/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c7332-readord3-rewrite-claim-no-rule`](c7332-readord3-rewrite-claim-no-rule/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c75-dd-t03-applied-blocks`](c75-dd-t03-applied-blocks/end.toml) | `finals/open` | [`kk:t15-eq-ensures`](../texts/t15-eq-ensures/entry.toml) | 3 + default |
| [`c7705-eqprio2-arg-empty-intersection`](c7705-eqprio2-arg-empty-intersection/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c7796-eqprio3-keq-empty-meet-nested`](c7796-eqprio3-keq-empty-meet-nested/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c7797-eqprio3-keq-empty-meet-flat`](c7797-eqprio3-keq-empty-meet-flat/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c7798-eqprio3-keq-top-arg-nested`](c7798-eqprio3-keq-top-arg-nested/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c7799-eqprio3-keq-top-arg-flat`](c7799-eqprio3-keq-top-arg-flat/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c8001-ctlland-eq-simplification-read`](c8001-ctlland-eq-simplification-read/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c8033-ctlland-t401-inj-inj-common-lower-ignored`](c8033-ctlland-t401-inj-inj-common-lower-ignored/end.toml) | `finals` | [`kk:t14-total-no-equation`](../texts/t14-total-no-equation/entry.toml) | 1 |
| [`c8062-ctlland-setaudit-cond-split-seen-concat`](c8062-ctlland-setaudit-cond-split-seen-concat/end.toml) | `finals` | [`kk:t14-total-no-equation`](../texts/t14-total-no-equation/entry.toml) | 1 |
| [`c8261-burnhost-round-schema`](c8261-burnhost-round-schema/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c840-selfcyc-self-application-final`](c840-selfcyc-self-application-final/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 + default |
| [`c8518-burneq-closed-count`](c8518-burneq-closed-count/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c8519-burneq-list-empty-input`](c8519-burneq-list-empty-input/end.toml) | `open` | [`kk:t30-hooks-strict`](../texts/t30-hooks-strict/entry.toml) | 1 + default |
| [`c8660-burn-coll-empty-argument`](c8660-burn-coll-empty-argument/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c8955-unit-boolean-decided`](c8955-unit-boolean-decided/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c9404-thin-literal-equation-members`](c9404-thin-literal-equation-members/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c9405-thin-literal-equation-members-swapped`](c9405-thin-literal-equation-members-swapped/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c9453-finite-equation-countdown`](c9453-finite-equation-countdown/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 + default |
| [`c9454-duplicate-equations-once`](c9454-duplicate-equations-once/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 + default |
| [`c9501-deep-written-equation-sides`](c9501-deep-written-equation-sides/end.toml) | `finals` | [`kk:t11-eq-applies`](../texts/t11-eq-applies/entry.toml) | 1 |
| [`c9502-deep-written-rule-sides`](c9502-deep-written-rule-sides/end.toml) | `finals` | [`kk:t10-fn-innermost`](../texts/t10-fn-innermost/entry.toml) | 1 |
| [`c9546-simplification-variable-keys-beside-hooks`](c9546-simplification-variable-keys-beside-hooks/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c9547-simplification-false-claim-beside-definition`](c9547-simplification-false-claim-beside-definition/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c9548-simplification-preserves-definedness-beside-hooks`](c9548-simplification-preserves-definedness-beside-hooks/end.toml) | `finals` | [`kk:t217-simp-ens`](../texts/t217-simp-ens/entry.toml) | 1 |
| [`c9558-equation-bool-ensures-holds`](c9558-equation-bool-ensures-holds/end.toml) | `finals` | [`kk:t15-eq-ensures`](../texts/t15-eq-ensures/entry.toml) | 1 |
| [`c9559-equation-bool-ensures-fails-blocks-owise`](c9559-equation-bool-ensures-fails-blocks-owise/end.toml) | `finals` | [`kk:t15-eq-ensures`](../texts/t15-eq-ensures/entry.toml) | 1 |
| [`c9700-hook-eq-poly-three-variables-grid-read`](c9700-hook-eq-poly-three-variables-grid-read/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c9701-hook-eq-poly-four-variables-past-read-cap`](c9701-hook-eq-poly-four-variables-past-read-cap/end.toml) | `nomodel` | [`kk:t340-hook-eq-values`](../texts/t340-hook-eq-values/entry.toml) | 1 |
| [`c9811-three-equations-empty-first`](c9811-three-equations-empty-first/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c9812-three-equations-empty-last`](c9812-three-equations-empty-last/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c9819-written-values-two-ctors-a`](c9819-written-values-two-ctors-a/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c9820-written-values-two-ctors-b`](c9820-written-values-two-ctors-b/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c9821-empty-beside-unstated-empty-first`](c9821-empty-beside-unstated-empty-first/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c9822-empty-beside-unstated-unstated-first`](c9822-empty-beside-unstated-unstated-first/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c9841-equalities-stop-then-apart`](c9841-equalities-stop-then-apart/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c9842-equalities-apart-then-stop`](c9842-equalities-apart-then-stop/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |
| [`c9845-written-values-two-ctors-open`](c9845-written-values-two-ctors-open/end.toml) | `nomodel` | [`kk:t836-written-facts-no-denotation`](../texts/t836-written-facts-no-denotation/entry.toml) | 1 |

</details>

## float

_112 controls._

<details>
<summary>Show all 112 `float` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c1003-float-atan2-order`](c1003-float-atan2-order/end.toml) | `open` | [`kk:t532-float-atan2`](../texts/t532-float-atan2/entry.toml) | 1 + default |
| [`c1004-float-exponent-value`](c1004-float-exponent-value/end.toml) | `open` | [`kk:t728-float-exponent`](../texts/t728-float-exponent/entry.toml) | 1 + default |
| [`c10152-t90-infinity-spelling-sort-variable`](c10152-t90-infinity-spelling-sort-variable/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c12460-float-quotient-third-at-fifty-two-bits`](c12460-float-quotient-third-at-fifty-two-bits/end.toml) | `open` | [`kk:t804-float-inexact-arithmetic`](../texts/t804-float-inexact-arithmetic/entry.toml) | 1 + default |
| [`c12462-float-int-conversion-past-two-to-fifty-four`](c12462-float-int-conversion-past-two-to-fifty-four/end.toml) | `open` | [`kk:t142-float-inexact-rounding`](../texts/t142-float-inexact-rounding/entry.toml) | 1 + default |
| [`c12471-float-root-fifth-of-ten`](c12471-float-root-fifth-of-ten/end.toml) | `finals/open` | [`kk:t843-float-root-inexact`](../texts/t843-float-root-inexact/entry.toml) | 2 + default |
| [`c12472-float-int-conversion-binary32-double-rounding`](c12472-float-int-conversion-binary32-double-rounding/end.toml) | `open` | [`kk:t142-float-inexact-rounding`](../texts/t142-float-inexact-rounding/entry.toml) | 1 + default |
| [`c12933-pow-negative-base-least-subnormal-exponent`](c12933-pow-negative-base-least-subnormal-exponent/end.toml) | `unsupported` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c1312-float-rat2float-underflow`](c1312-float-rat2float-underflow/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c1313-float-rat2float-zero`](c1313-float-rat2float-zero/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c1323-string-floatformat-infinity`](c1323-string-floatformat-infinity/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c1330-float-minvalue-t442-negative-field`](c1330-float-minvalue-t442-negative-field/end.toml) | `finals` | [`kk:t442-float-nonpositive-format-field`](../texts/t442-float-nonpositive-format-field/entry.toml) | 1 + default |
| [`c1331-float-round-t442-negative-field`](c1331-float-round-t442-negative-field/end.toml) | `finals` | [`kk:t442-float-nonpositive-format-field`](../texts/t442-float-nonpositive-format-field/entry.toml) | 1 + default |
| [`c1333-float-minvalue-t525-p1x1`](c1333-float-minvalue-t525-p1x1/end.toml) | `finals` | [`kk:t525-float-bounds-no-positive-datum`](../texts/t525-float-bounds-no-positive-datum/entry.toml) | 1 + default |
| [`c1335-float-round-t142-inexact`](c1335-float-round-t142-inexact/end.toml) | `open` | [`kk:t142-float-inexact-rounding`](../texts/t142-float-inexact-rounding/entry.toml) | 1 + default |
| [`c1336-float-round-t142-tie`](c1336-float-round-t142-tie/end.toml) | `open` | [`kk:t142-float-inexact-rounding`](../texts/t142-float-inexact-rounding/entry.toml) | 1 + default |
| [`c1337-float-maxvalue-t525-p1x1`](c1337-float-maxvalue-t525-p1x1/end.toml) | `finals` | [`kk:t525-float-bounds-no-positive-datum`](../texts/t525-float-bounds-no-positive-datum/entry.toml) | 1 |
| [`c1340-floatnan-rem-nan-probes`](c1340-floatnan-rem-nan-probes/end.toml) | `open` | [`kk:t809-float-rem-special-operands`](../texts/t809-float-rem-special-operands/entry.toml) | 1 + default |
| [`c1590-kdt90-overflow-binary64`](c1590-kdt90-overflow-binary64/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c1591-kdt90-overflow-p24x8`](c1591-kdt90-overflow-p24x8/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c1783-kdfollowc-t147-isinfinite-infinity`](c1783-kdfollowc-t147-isinfinite-infinity/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c1821-s2f-t470-string2float-above-range`](c1821-s2f-t470-string2float-above-range/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c1822-kdinf-t90-infinity-sign-format-apart`](c1822-kdinf-t90-infinity-sign-format-apart/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c2001-string-floatformat-hex-t797-rest`](c2001-string-floatformat-hex-t797-rest/end.toml) | `finals` | [`kk:t797-floatformat-hex-binary`](../texts/t797-floatformat-hex-binary/entry.toml) | 1 + default |
| [`c2061-string-floatformat-t472-own-precision`](c2061-string-floatformat-t472-own-precision/end.toml) | `open` | [`kk:t472-floatformat-mpfr-precision`](../texts/t472-floatformat-mpfr-precision/entry.toml) | 1 + default |
| [`c2062-string-floatformat-t472-zero-sign`](c2062-string-floatformat-t472-zero-sign/end.toml) | `open` | [`kk:t472-floatformat-mpfr-precision`](../texts/t472-floatformat-mpfr-precision/entry.toml) | 1 + default |
| [`c2063-string-floatformat-t472-tie`](c2063-string-floatformat-t472-tie/end.toml) | `open` | [`kk:t472-floatformat-mpfr-precision`](../texts/t472-floatformat-mpfr-precision/entry.toml) | 1 + default |
| [`c2076-string-floatformat-hex-t797-rest-any`](c2076-string-floatformat-hex-t797-rest-any/end.toml) | `finals` | [`kk:t797-floatformat-hex-binary`](../texts/t797-floatformat-hex-binary/entry.toml) | 1 + default |
| [`c2077-string-floatformat-hex-t808-zero`](c2077-string-floatformat-hex-t808-zero/end.toml) | `open` | [`kk:t472-floatformat-mpfr-precision`](../texts/t472-floatformat-mpfr-precision/entry.toml) | 1 + default |
| [`c2520-floatzero-t90-midway-even`](c2520-floatzero-t90-midway-even/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c2521-floatzero-t143-int2float-zero`](c2521-floatzero-t143-int2float-zero/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c2522-floatzero-t143-zero-product-sign`](c2522-floatzero-t143-zero-product-sign/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c2523-floatzero-t143-round-zero`](c2523-floatzero-t143-round-zero/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c2939-small3-t90-infinity-token-spellings`](c2939-small3-t90-infinity-token-spellings/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c2940-small3-t144-infinity-token-number-apart`](c2940-small3-t144-infinity-token-number-apart/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c324-floatslice-literal-range`](c324-floatslice-literal-range/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c3683-floatnan2-log-nan-rest`](c3683-floatnan2-log-nan-rest/end.toml) | `open` | [`kk:t848-float-log-tan-asin-acos-special-operands`](../texts/t848-float-log-tan-asin-acos-special-operands/entry.toml) | 1 + default |
| [`c3685-floatnan2-max-nan-rest`](c3685-floatnan2-max-nan-rest/end.toml) | `open` | [`kk:t846-float-max-min-special-operands`](../texts/t846-float-max-min-special-operands/entry.toml) | 1 + default |
| [`c3686-floatnan2-min-nan-total`](c3686-floatnan2-min-nan-total/end.toml) | `open` | [`kk:t846-float-max-min-special-operands`](../texts/t846-float-max-min-special-operands/entry.toml) | 1 + default |
| [`c3930-floatnan3-add-nan-rest`](c3930-floatnan3-add-nan-rest/end.toml) | `open` | [`kk:t837-float-arith-nan-operand`](../texts/t837-float-arith-nan-operand/entry.toml) | 1 + default |
| [`c3931-floatnan3-round-nan-rest`](c3931-floatnan3-round-nan-rest/end.toml) | `open` | [`kk:t847-float-round-special-operands`](../texts/t847-float-round-special-operands/entry.toml) | 1 + default |
| [`c3932-floatnan3-root-nan-rest`](c3932-floatnan3-root-nan-rest/end.toml) | `open` | [`kk:t844-float-root-special-operands`](../texts/t844-float-root-special-operands/entry.toml) | 1 + default |
| [`c3933-floatnan3-pow-nan-rest`](c3933-floatnan3-pow-nan-rest/end.toml) | `open` | [`kk:t837-float-arith-nan-operand`](../texts/t837-float-arith-nan-operand/entry.toml) | 1 + default |
| [`c3937-floatnan3-atan2-quarter-turn-total`](c3937-floatnan3-atan2-quarter-turn-total/end.toml) | `open` | [`kk:t532-float-atan2`](../texts/t532-float-atan2/entry.toml) | 1 + default |
| [`c3938-floatnan4-exp-number-not-total`](c3938-floatnan4-exp-number-not-total/end.toml) | `open` | [`kk:t725-float-exp-sin-cos-atan`](../texts/t725-float-exp-sin-cos-atan/entry.toml) | 1 + default |
| [`c3939-floatnan4-pow-nan-unit-pair`](c3939-floatnan4-pow-nan-unit-pair/end.toml) | `open` | [`kk:t837-float-arith-nan-operand`](../texts/t837-float-arith-nan-operand/entry.toml) | 1 + default |
| [`c4091-floatfmtk-p20x4-at-threshold`](c4091-floatfmtk-p20x4-at-threshold/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c4093-floatfmtk-p53x12-past-ten-400`](c4093-floatfmtk-p53x12-past-ten-400/end.toml) | `open` | [`kk:t728-float-exponent`](../texts/t728-float-exponent/entry.toml) | 1 + default |
| [`c4253-h2none3-t145-single-plus-nan-unnamed`](c4253-h2none3-t145-single-plus-nan-unnamed/end.toml) | `open` | [`kk:t837-float-arith-nan-operand`](../texts/t837-float-arith-nan-operand/entry.toml) | 1 + default |
| [`c4270-floatround-atan2-one-one`](c4270-floatround-atan2-one-one/end.toml) | `open` | [`kk:t532-float-atan2`](../texts/t532-float-atan2/entry.toml) | 1 + default |
| [`c4271-floatround-rem-nan-isnan-sign`](c4271-floatround-rem-nan-isnan-sign/end.toml) | `open` | [`kk:t809-float-rem-special-operands`](../texts/t809-float-rem-special-operands/entry.toml) | 1 + default |
| [`c4308-audit12-t143-abs-zero-stands`](c4308-audit12-t143-abs-zero-stands/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c4431-floatsup-t819-root-negative-zero`](c4431-floatsup-t819-root-negative-zero/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c4432-floatsup-t825-exponent-subnormal`](c4432-floatsup-t825-exponent-subnormal/end.toml) | `open` | [`kk:t728-float-exponent`](../texts/t728-float-exponent/entry.toml) | 1 + default |
| [`c4550-floatsup4-t809-rem-zero-result-negative`](c4550-floatsup4-t809-rem-zero-result-negative/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c4641-floatsup5-r2f-zero-negative-denominator`](c4641-floatsup5-r2f-zero-negative-denominator/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c4751-floatsup7-log-infinity-rest`](c4751-floatsup7-log-infinity-rest/end.toml) | `open` | [`kk:t848-float-log-tan-asin-acos-special-operands`](../texts/t848-float-log-tan-asin-acos-special-operands/entry.toml) | 1 + default |
| [`c502-floatslice-t90-no-point`](c502-floatslice-t90-no-point/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c503-floatslice-t90-signed-fraction`](c503-floatslice-t90-signed-fraction/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c506-floatslice-t145-two-formats`](c506-floatslice-t145-two-formats/end.toml) | `open` | [`kk:t145-float-arith-two-formats`](../texts/t145-float-arith-two-formats/entry.toml) | 1 + default |
| [`c509-floatslice-zero-difference-stated`](c509-floatslice-zero-difference-stated/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c511-floatslice-t290-written-sign`](c511-floatslice-t290-written-sign/end.toml) | `open` | [`kk:t290-float-literal-neg-zero`](../texts/t290-float-literal-neg-zero/entry.toml) | 1 + default |
| [`c5114-port2-rem-total-infinite-dividend`](c5114-port2-rem-total-infinite-dividend/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c5115-port2-rem-total-infinite-divisor`](c5115-port2-rem-total-infinite-divisor/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c5710-n1c-t143-neg-infinity-inside`](c5710-n1c-t143-neg-infinity-inside/end.toml) | `finals` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c5711-n1c-t143-float2int-infinity-inside`](c5711-n1c-t143-float2int-infinity-inside/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c5712-n1c-t143-nan-sign-after-negation-inside`](c5712-n1c-t143-nan-sign-after-negation-inside/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c5841-strictsweep2-t525-minvalue-held`](c5841-strictsweep2-t525-minvalue-held/end.toml) | `finals` | [`kk:t525-float-bounds-no-positive-datum`](../texts/t525-float-bounds-no-positive-datum/entry.toml) | 1 + default |
| [`c5870-strictsweep3-t143-abs-nan-held`](c5870-strictsweep3-t143-abs-nan-held/end.toml) | `finals` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c5871-strictsweep3-t143-neg-zero-held`](c5871-strictsweep3-t143-neg-zero-held/end.toml) | `finals` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c5872-strictsweep3-t143-zero-result-sign-held`](c5872-strictsweep3-t143-zero-result-sign-held/end.toml) | `finals` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c5873-strictsweep3-t143-floor-infinity-held`](c5873-strictsweep3-t143-floor-infinity-held/end.toml) | `finals` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c5874-strictsweep3-t537-above-range-held`](c5874-strictsweep3-t537-above-range-held/end.toml) | `finals` | [`kk:t537-rat2float-nearest`](../texts/t537-rat2float-nearest/entry.toml) | 1 + default |
| [`c6315-survkill-t141-thin-pair-apart`](c6315-survkill-t141-thin-pair-apart/end.toml) | `finals` | [`kk:t141-float-thin-formats`](../texts/t141-float-thin-formats/entry.toml) | 1 |
| [`c7504-collwrite-t356-fill-held-copies`](c7504-collwrite-t356-fill-held-copies/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c7508-collwrite2-t356-fill-off-range-no-copy`](c7508-collwrite2-t356-fill-off-range-no-copy/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c761-kdfloat6-literal-at-threshold`](c761-kdfloat6-literal-at-threshold/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c762-kdfloat6-t144-infinity-ends`](c762-kdfloat6-t144-infinity-ends/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c7650-t2halt-zero-p2x22`](c7650-t2halt-zero-p2x22/end.toml) | `finals` | [`kk:t141-float-thin-formats`](../texts/t141-float-thin-formats/entry.toml) | 1 |
| [`c7651-t2halt-p3x66-tie`](c7651-t2halt-p3x66-tie/end.toml) | `finals` | [`kk:t141-float-thin-formats`](../texts/t141-float-thin-formats/entry.toml) | 1 |
| [`c7652-t2halt-box-edge-m17`](c7652-t2halt-box-edge-m17/end.toml) | `finals` | [`kk:t141-float-thin-formats`](../texts/t141-float-thin-formats/entry.toml) | 1 |
| [`c7653-t2halt-box-past-m18`](c7653-t2halt-box-past-m18/end.toml) | `finals` | [`kk:t141-float-thin-formats`](../texts/t141-float-thin-formats/entry.toml) | 1 |
| [`c7654-t2halt-box-edge-n16384`](c7654-t2halt-box-edge-n16384/end.toml) | `finals` | [`kk:t141-float-thin-formats`](../texts/t141-float-thin-formats/entry.toml) | 1 |
| [`c7655-t2halt-box-past-n16385`](c7655-t2halt-box-past-n16385/end.toml) | `finals` | [`kk:t141-float-thin-formats`](../texts/t141-float-thin-formats/entry.toml) | 1 |
| [`c7656-t2halt-zero-p2x17`](c7656-t2halt-zero-p2x17/end.toml) | `finals` | [`kk:t141-float-thin-formats`](../texts/t141-float-thin-formats/entry.toml) | 1 |
| [`c7714-hooks4-ite-float-no-format-branch`](c7714-hooks4-ite-float-no-format-branch/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c7786-hostsize2-float-overflow`](c7786-hostsize2-float-overflow/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c7788-hostsize2-float-scale`](c7788-hostsize2-float-scale/end.toml) | `finals` | [`kk:t470-string2float-off-syntax`](../texts/t470-string2float-off-syntax/entry.toml) | 1 |
| [`c8008-ctlland-t145-rest-taken`](c8008-ctlland-t145-rest-taken/end.toml) | `open` | [`kk:t145-float-arith-two-formats`](../texts/t145-float-arith-two-formats/entry.toml) | 1 + default |
| [`c8020-ctlland-t90-literal-forms-productions-taken`](c8020-ctlland-t90-literal-forms-productions-taken/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c8021-ctlland-t90-literal-forms-prose-form-taken`](c8021-ctlland-t90-literal-forms-prose-form-taken/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c8028-ctlland-t143-unnamed-nan-class-unread`](c8028-ctlland-t143-unnamed-nan-class-unread/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c8029-ctlland-t143-unnamed-zero-class-unread`](c8029-ctlland-t143-unnamed-zero-class-unread/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c8031-ctlland-t296-keq-unnamed-unread`](c8031-ctlland-t296-keq-unnamed-unread/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c8038-ctlland-t470-string2float-nan-some-nan-taken`](c8038-ctlland-t470-string2float-nan-some-nan-taken/end.toml) | `finals` | [`kk:t470-string2float-off-syntax`](../texts/t470-string2float-off-syntax/entry.toml) | 1 |
| [`c8039-ctlland-t471-round-trip-nan-some-nan-taken`](c8039-ctlland-t471-round-trip-nan-some-nan-taken/end.toml) | `finals` | [`kk:t471-float2string-spelling`](../texts/t471-float2string-spelling/entry.toml) | 1 |
| [`c8044-ctlland-t837-pow-declaration-taken`](c8044-ctlland-t837-pow-declaration-taken/end.toml) | `open` | [`kk:t837-float-arith-nan-operand`](../texts/t837-float-arith-nan-operand/entry.toml) | 1 + default |
| [`c8045-ctlland-t90-nan-literal-identity-occurrence-distinct-taken`](c8045-ctlland-t90-nan-literal-identity-occurrence-distinct-taken/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c8046-ctlland-t90-nan-literal-sign-rest-taken`](c8046-ctlland-t90-nan-literal-sign-rest-taken/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c810-kdfloat7-t143-infinity-rest`](c810-kdfloat7-t143-infinity-rest/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c811-kdfloat7-unnamed-defined`](c811-kdfloat7-unnamed-defined/end.toml) | `finals/open` | [`kk:t145-float-arith-two-formats`](../texts/t145-float-arith-two-formats/entry.toml) | 2 + default |
| [`c832-kdfloat8-range-match-range`](c832-kdfloat8-range-match-range/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c833-kdfloat8-range-match-number`](c833-kdfloat8-range-match-number/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c834-kdfloat9-range-total-unnamed`](c834-kdfloat9-range-total-unnamed/end.toml) | `open` | [`kk:t143-float-special-operands`](../texts/t143-float-special-operands/entry.toml) | 1 + default |
| [`c8940-burnmisc-thin-same`](c8940-burnmisc-thin-same/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c952-kdunnamed-not-of-range-sign`](c952-kdunnamed-not-of-range-sign/end.toml) | `open` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 + default |
| [`c9761-hostsize3-float-overflow-respelled`](c9761-hostsize3-float-overflow-respelled/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c9767-hostsize3-float-overflow-wide-format`](c9767-hostsize3-float-overflow-wide-format/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c9768-hostsize3-float-overflow-thin-format`](c9768-hostsize3-float-overflow-thin-format/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c9769-hostsize4-far-overflow-keq-infinity`](c9769-hostsize4-far-overflow-keq-infinity/end.toml) | `open` | [`kk:t144-float-comparisons`](../texts/t144-float-comparisons/entry.toml) | 1 + default |
| [`c9770-hostsize4-far-overflow-mantissa-digits`](c9770-hostsize4-far-overflow-mantissa-digits/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |
| [`c9771-hostsize4-far-overflow-read-back`](c9771-hostsize4-far-overflow-read-back/end.toml) | `finals` | [`kk:t90-float-literal-forms`](../texts/t90-float-literal-forms/entry.toml) | 1 |

</details>

## frontend

_13 controls._

<details>
<summary>Show all 13 `frontend` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c1042-gram-claim-sentence`](c1042-gram-claim-sentence/end.toml) | `finals` | [`kk:t692-claim-sentence`](../texts/t692-claim-sentence/entry.toml) | 1 |
| [`c1060-attr-no-sentence-keys`](c1060-attr-no-sentence-keys/end.toml) | `finals` | [`kk:t757-cool-attribute`](../texts/t757-cool-attribute/entry.toml) | 1 |
| [`c10702-owedfix-alias-erratum-nojunk-split`](c10702-owedfix-alias-erratum-nojunk-split/end.toml) | `finals` | [`kk:t224-all-path-alias`](../texts/t224-all-path-alias/entry.toml) | 1 |
| [`c10703-owedfix-alias-declared-nojunk-split`](c10703-owedfix-alias-declared-nojunk-split/end.toml) | `finals` | [`kk:t224-all-path-alias`](../texts/t224-all-path-alias/entry.toml) | 1 |
| [`c3520-kdhours1-t692-claim-no-step`](c3520-kdhours1-t692-claim-no-step/end.toml) | `finals` | [`kk:t692-claim-sentence`](../texts/t692-claim-sentence/entry.toml) | 1 |
| [`c4022-smalli3-alias-binder-renamed`](c4022-smalli3-alias-binder-renamed/end.toml) | `finals` | [`kk:t224-all-path-alias`](../texts/t224-all-path-alias/entry.toml) | 1 |
| [`c4840-kundecl-t760-cells-initializer`](c4840-kundecl-t760-cells-initializer/end.toml) | `finals` | [`kk:t760-configuration-cell-sorts`](../texts/t760-configuration-cell-sorts/entry.toml) | 1 |
| [`c4841-kundecl-t107-generated-attributes`](c4841-kundecl-t107-generated-attributes/end.toml) | `finals` | [`kk:t107-generated-names`](../texts/t107-generated-names/entry.toml) | 1 |
| [`c4842-kundecl-t166-macro-kinds`](c4842-kundecl-t166-macro-kinds/end.toml) | `finals` | [`kk:t166-macro`](../texts/t166-macro/entry.toml) | 1 |
| [`c4880-njnest-kundecl-full-nojunk`](c4880-njnest-kundecl-full-nojunk/end.toml) | `finals` | [`kk:t760-configuration-cell-sorts`](../texts/t760-configuration-cell-sorts/entry.toml) | 1 |
| [`c4881-njnest-kundecl-nojunk-no-initializers`](c4881-njnest-kundecl-nojunk-no-initializers/end.toml) | `finals` | [`kk:t760-configuration-cell-sorts`](../texts/t760-configuration-cell-sorts/entry.toml) | 1 |
| [`c7318-readord-setvar-label`](c7318-readord-setvar-label/end.toml) | `open` | [`kk:t756-symbol-label-names`](../texts/t756-symbol-label-names/entry.toml) | 1 + default |
| [`c7319-readord-setvar-mirror`](c7319-readord-setvar-mirror/end.toml) | `open` | [`kk:t756-symbol-label-names`](../texts/t756-symbol-label-names/entry.toml) | 1 + default |

</details>

## integers

_49 controls._

<details>
<summary>Show all 49 `integers` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c1064-sort-rat-pairs`](c1064-sort-rat-pairs/end.toml) | `finals` | [`kk:t239-rat-makerat-overlap`](../texts/t239-rat-makerat-overlap/entry.toml) | 1 |
| [`c10943-t405-rat-add-foreign-elements-after-step`](c10943-t405-rat-add-foreign-elements-after-step/end.toml) | `finals` | [`kk:t763-rat-sort`](../texts/t763-rat-sort/entry.toml) | 1 |
| [`c1105-mintundesc-t473-bytes2mint`](c1105-mintundesc-t473-bytes2mint/end.toml) | `finals` | [`kk:t473-mint-bytes-conversion`](../texts/t473-mint-bytes-conversion/entry.toml) | 1 |
| [`c11901-t499-width-13-host-rows`](c11901-t499-width-13-host-rows/end.toml) | `finals` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 |
| [`c12940-mint-no-width-name-only`](c12940-mint-no-width-name-only/end.toml) | `finals` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 |
| [`c12941-mint-no-width-nat-carried`](c12941-mint-no-width-nat-carried/end.toml) | `finals` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 |
| [`c1588-mintwidth-t800-name-only-parts`](c1588-mintwidth-t800-name-only-parts/end.toml) | `open` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 + default |
| [`c1589-mintwidth-t800-name-parts-nat`](c1589-mintwidth-t800-name-parts-nat/end.toml) | `open` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 + default |
| [`c1595-mintwidth-t800-nat-only-parts`](c1595-mintwidth-t800-nat-only-parts/end.toml) | `open` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 + default |
| [`c1723-kddefgaps-t307-ceil-undefined`](c1723-kddefgaps-t307-ceil-undefined/end.toml) | `finals` | [`kk:t31-int-division`](../texts/t31-int-division/entry.toml) | 1 |
| [`c2150-minthost-t560-min-max`](c2150-minthost-t560-min-max/end.toml) | `finals` | [`kk:t560-mint-min-max`](../texts/t560-mint-min-max/entry.toml) | 1 |
| [`c2151-minthost-t561-pow-64`](c2151-minthost-t561-pow-64/end.toml) | `finals` | [`kk:t561-mint-pow`](../texts/t561-mint-pow/entry.toml) | 1 |
| [`c2152-minthost-t562-round`](c2152-minthost-t562-round/end.toml) | `finals` | [`kk:t562-mint-round`](../texts/t562-mint-round/entry.toml) | 1 |
| [`c2153-minthost-t473-mint2bytes`](c2153-minthost-t473-mint2bytes/end.toml) | `finals` | [`kk:t473-mint-bytes-conversion`](../texts/t473-mint-bytes-conversion/entry.toml) | 1 |
| [`c2193-fincount-mint1-three-nullary-nomodel`](c2193-fincount-mint1-three-nullary-nomodel/end.toml) | `nomodel` | [`kk:t810-mint-carrier`](../texts/t810-mint-carrier/entry.toml) | 1 |
| [`c2279-kdside1-t234-lhs-ceil-undefined`](c2279-kdside1-t234-lhs-ceil-undefined/end.toml) | `finals` | [`kk:t31-int-division`](../texts/t31-int-division/entry.toml) | 1 |
| [`c2310-libhook-t405-foreign-defined`](c2310-libhook-t405-foreign-defined/end.toml) | `open` | [`kk:t468-rand-uuid-results`](../texts/t468-rand-uuid-results/entry.toml) | 1 + default |
| [`c340-mintslice-values`](c340-mintslice-values/end.toml) | `open` | [`kk:t427-mint-literal-width`](../texts/t427-mint-literal-width/entry.toml) | 1 + default |
| [`c341-mintslice-t427-residue`](c341-mintslice-t427-residue/end.toml) | `open` | [`kk:t427-mint-literal-width`](../texts/t427-mint-literal-width/entry.toml) | 1 + default |
| [`c3650-param5-t823-no-width`](c3650-param5-t823-no-width/end.toml) | `finals` | [`kk:t823-mint-no-width`](../texts/t823-mint-no-width/entry.toml) | 1 |
| [`c3940-bytes1-t473-mint2bytes-total-unnamed`](c3940-bytes1-t473-mint2bytes-total-unnamed/end.toml) | `finals` | [`kk:t427-mint-literal-width`](../texts/t427-mint-literal-width/entry.toml) | 1 |
| [`c3941-bytes1-t473-mint2bytes-rest-defined`](c3941-bytes1-t473-mint2bytes-rest-defined/end.toml) | `finals` | [`kk:t473-mint-bytes-conversion`](../texts/t473-mint-bytes-conversion/entry.toml) | 1 |
| [`c4040-kdside3-t745-floor-iff-strict`](c4040-kdside3-t745-floor-iff-strict/end.toml) | `finals` | [`kk:t31-int-division`](../texts/t31-int-division/entry.toml) | 1 |
| [`c4041-side4-t745-floor-iff-both-empty`](c4041-side4-t745-floor-iff-both-empty/end.toml) | `finals` | [`kk:t31-int-division`](../texts/t31-int-division/entry.toml) | 1 |
| [`c4080-param7-t823-census-no-claim`](c4080-param7-t823-census-no-claim/end.toml) | `finals` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 |
| [`c4203-audit9-t427-literal-stands`](c4203-audit9-t427-literal-stands/end.toml) | `open` | [`kk:t427-mint-literal-width`](../texts/t427-mint-literal-width/entry.toml) | 1 + default |
| [`c4216-h2none-t202-pow-negative-written-one-value`](c4216-h2none-t202-pow-negative-written-one-value/end.toml) | `open` | [`kk:t202-int-pow-negative`](../texts/t202-int-pow-negative/entry.toml) | 1 + default |
| [`c4252-h2none3-t562-round-same-width-rest`](c4252-h2none3-t562-round-same-width-rest/end.toml) | `open` | [`kk:t468-rand-uuid-results`](../texts/t468-rand-uuid-results/entry.toml) | 1 + default |
| [`c4260-hoursland2-t468-mint2bytes-function-only`](c4260-hoursland2-t468-mint2bytes-function-only/end.toml) | `open` | [`kk:t468-rand-uuid-results`](../texts/t468-rand-uuid-results/entry.toml) | 1 + default |
| [`c4262-hoursland5-t441-udiv-instance-total-zero`](c4262-hoursland5-t441-udiv-instance-total-zero/end.toml) | `open` | [`kk:t441-mint-division-by-zero`](../texts/t441-mint-division-by-zero/entry.toml) | 1 + default |
| [`c4263-hoursland5-t468-mint2bytes-instance-function-only`](c4263-hoursland5-t468-mint2bytes-instance-function-only/end.toml) | `open` | [`kk:t468-rand-uuid-results`](../texts/t468-rand-uuid-results/entry.toml) | 1 + default |
| [`c4430-mutkill-t468-world-rand-dropped`](c4430-mutkill-t468-world-rand-dropped/end.toml) | `open` | [`kk:t468-rand-uuid-results`](../texts/t468-rand-uuid-results/entry.toml) | 1 + default |
| [`c522-mintslice-t473-mint2bytes-unnamed`](c522-mintslice-t473-mint2bytes-unnamed/end.toml) | `finals` | [`kk:t427-mint-literal-width`](../texts/t427-mint-literal-width/entry.toml) | 1 |
| [`c6953-mintcensus3-t823-dropped-non-literal-string`](c6953-mintcensus3-t823-dropped-non-literal-string/end.toml) | `finals` | [`kk:t427-mint-literal-width`](../texts/t427-mint-literal-width/entry.toml) | 1 |
| [`c7716-hooks4-int-pow-past-host-box`](c7716-hooks4-int-pow-past-host-box/end.toml) | `finals` | [`kk:t202-int-pow-negative`](../texts/t202-int-pow-negative/entry.toml) | 1 |
| [`c7718-hooks4-powmod-huge-exponent`](c7718-hooks4-powmod-huge-exponent/end.toml) | `finals` | [`kk:t203-int-powmod`](../texts/t203-int-powmod/entry.toml) | 1 |
| [`c7780-hostsize2-bitrange`](c7780-hostsize2-bitrange/end.toml) | `finals` | [`kk:t201-int-bitrange`](../texts/t201-int-bitrange/entry.toml) | 1 |
| [`c7781-hostsize2-pad-mint`](c7781-hostsize2-pad-mint/end.toml) | `finals` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 |
| [`c7783-hostsize2-mint-literal`](c7783-hostsize2-mint-literal/end.toml) | `finals` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 |
| [`c7785-hostsize2-list-size-mint`](c7785-hostsize2-list-size-mint/end.toml) | `finals` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 |
| [`c7787-hostsize2-rat2float`](c7787-hostsize2-rat2float/end.toml) | `finals` | [`kk:t200-int-shift-log2`](../texts/t200-int-shift-log2/entry.toml) | 1 |
| [`c7823-hooks5-shift-zero`](c7823-hooks5-shift-zero/end.toml) | `finals` | [`kk:t200-int-shift-log2`](../texts/t200-int-shift-log2/entry.toml) | 1 |
| [`c8037-ctlland-t454-mint-signature-by-declaration`](c8037-ctlland-t454-mint-signature-by-declaration/end.toml) | `finals` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 |
| [`c8042-ctlland-t828-signed-division-unread`](c8042-ctlland-t828-signed-division-unread/end.toml) | `open` | [`kk:t800-mint-kore-width`](../texts/t800-mint-kore-width/entry.toml) | 1 + default |
| [`c8943-burnmisc-widthless-count`](c8943-burnmisc-widthless-count/end.toml) | `finals` | [`kk:t823-mint-no-width`](../texts/t823-mint-no-width/entry.toml) | 1 |
| [`c8997-r11fix-cover-other`](c8997-r11fix-cover-other/end.toml) | `finals` | [`kk:t427-mint-literal-width`](../texts/t427-mint-literal-width/entry.toml) | 1 |
| [`c9572-library-ediv-lemma-premise-flipped-used`](c9572-library-ediv-lemma-premise-flipped-used/end.toml) | `finals` | [`kk:t31-int-division`](../texts/t31-int-division/entry.toml) | 1 |
| [`c9573-library-lemmas-ediv-min-ediv-premise-flipped`](c9573-library-lemmas-ediv-min-ediv-premise-flipped/end.toml) | `finals` | [`kk:t715-int-min-max-abs`](../texts/t715-int-min-max-abs/entry.toml) | 1 |
| [`c9750-hook-past-bound-bound-variable`](c9750-hook-past-bound-bound-variable/end.toml) | `finals` | [`kk:t202-int-pow-negative`](../texts/t202-int-pow-negative/entry.toml) | 1 |

</details>

## kequal

_32 controls._

<details>
<summary>Show all 32 `kequal` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c10404-hookkept-in-and-ite-lemma-true`](c10404-hookkept-in-and-ite-lemma-true/end.toml) | `finals` | [`kk:t336-ite-own-hook`](../texts/t336-ite-own-hook/entry.toml) | 1 |
| [`c10653-t336-ite-swapped-kept-applied`](c10653-t336-ite-swapped-kept-applied/end.toml) | `finals` | [`kk:t32-keq-ite`](../texts/t32-keq-ite/entry.toml) | 1 |
| [`c10654-t336-ite-untaken-app-kept-applied`](c10654-t336-ite-untaken-app-kept-applied/end.toml) | `finals` | [`kk:t32-keq-ite`](../texts/t32-keq-ite/entry.toml) | 1 |
| [`c11202-keq-foreign-rat-pair`](c11202-keq-foreign-rat-pair/end.toml) | `finals` | [`kk:t32-keq-ite`](../texts/t32-keq-ite/entry.toml) | 1 |
| [`c1121-world-t524-log-remove-unnamed`](c1121-world-t524-log-remove-unnamed/end.toml) | `finals` | [`kk:t453-k-kitem-sort-hooks`](../texts/t453-k-kitem-sort-hooks/entry.toml) | 1 |
| [`c1200-kdparam-t789-rename-rest`](c1200-kdparam-t789-rename-rest/end.toml) | `open` | [`kk:t789-unification-world-results`](../texts/t789-unification-world-results/entry.toml) | 1 + default |
| [`c12423-attr-form-binder-twin-dropped`](c12423-attr-form-binder-twin-dropped/end.toml) | `open` | [`kk:t476-substitution-capture-aware`](../texts/t476-substitution-capture-aware/entry.toml) | 1 + default |
| [`c12424-attr-form-binder-payload`](c12424-attr-form-binder-payload/end.toml) | `open` | [`kk:t476-substitution-capture-aware`](../texts/t476-substitution-capture-aware/entry.toml) | 1 + default |
| [`c12425-attr-form-binder-sort-parameter`](c12425-attr-form-binder-sort-parameter/end.toml) | `open` | [`kk:t476-substitution-capture-aware`](../texts/t476-substitution-capture-aware/entry.toml) | 1 + default |
| [`c1275-kdmutwad-t787-time-dropped`](c1275-kdmutwad-t787-time-dropped/end.toml) | `open` | [`kk:t787-io-world-results`](../texts/t787-io-world-results/entry.toml) | 1 + default |
| [`c1276-kdmutwad-t775-kompileddir-rest`](c1276-kdmutwad-t775-kompileddir-rest/end.toml) | `open` | [`kk:t775-kreflection-world`](../texts/t775-kreflection-world/entry.toml) | 1 + default |
| [`c1277-kdmutwad-t775-kompileddir-dropped`](c1277-kdmutwad-t775-kompileddir-dropped/end.toml) | `open` | [`kk:t775-kreflection-world`](../texts/t775-kreflection-world/entry.toml) | 1 + default |
| [`c1278-kdmutwad-t781-timerstart-rest`](c1278-kdmutwad-t781-timerstart-rest/end.toml) | `open` | [`kk:t781-timer-world`](../texts/t781-timer-world/entry.toml) | 1 + default |
| [`c1279-kdmutwad-t781-timerstart-dropped`](c1279-kdmutwad-t781-timerstart-dropped/end.toml) | `open` | [`kk:t781-timer-world`](../texts/t781-timer-world/entry.toml) | 1 + default |
| [`c1280-kdmutwad-t788-address-rest`](c1280-kdmutwad-t788-address-rest/end.toml) | `open` | [`kk:t788-ffi-world-results`](../texts/t788-ffi-world-results/entry.toml) | 1 + default |
| [`c1281-kdmutwad-t788-address-dropped`](c1281-kdmutwad-t788-address-dropped/end.toml) | `open` | [`kk:t788-ffi-world-results`](../texts/t788-ffi-world-results/entry.toml) | 1 + default |
| [`c1282-kdmutwad-t792-sort-dropped`](c1282-kdmutwad-t792-sort-dropped/end.toml) | `open` | [`kk:t792-kreflection-sort-getsymbol`](../texts/t792-kreflection-sort-getsymbol/entry.toml) | 1 + default |
| [`c12828-hook-form-param-fn-writer-payload`](c12828-hook-form-param-fn-writer-payload/end.toml) | `unwritable` | [`kk:t778-ffi-hooks-ffitype`](../texts/t778-ffi-hooks-ffitype/entry.toml) | 1 |
| [`c12829-hook-form-param-fn-writer-twin`](c12829-hook-form-param-fn-writer-twin/end.toml) | `unwritable` | [`kk:t778-ffi-hooks-ffitype`](../texts/t778-ffi-hooks-ffitype/entry.toml) | 1 |
| [`c1302-io-t740-log-trace-unit`](c1302-io-t740-log-trace-unit/end.toml) | `finals` | [`kk:t104-kseq-attributes`](../texts/t104-kseq-attributes/entry.toml) | 1 |
| [`c1309-kdsubst-t796-middle-capture`](c1309-kdsubst-t796-middle-capture/end.toml) | `finals` | [`kk:t796-binder-middle-nonterminals`](../texts/t796-binder-middle-nonterminals/entry.toml) | 1 |
| [`c1490-kdsubst-t476-substone`](c1490-kdsubst-t476-substone/end.toml) | `open` | [`kk:t476-substitution-capture-aware`](../texts/t476-substitution-capture-aware/entry.toml) | 1 + default |
| [`c1491-kdsubst-t476-capture`](c1491-kdsubst-t476-capture/end.toml) | `open` | [`kk:t476-substitution-capture-aware`](../texts/t476-substitution-capture-aware/entry.toml) | 1 + default |
| [`c1782-kdfollowc-t796-let-substone`](c1782-kdfollowc-t796-let-substone/end.toml) | `open` | [`kk:t796-binder-middle-nonterminals`](../texts/t796-binder-middle-nonterminals/entry.toml) | 1 + default |
| [`c3660-ffifree-t778-free-unwritable`](c3660-ffifree-t778-free-unwritable/end.toml) | `unwritable` | [`kk:t778-ffi-hooks-ffitype`](../texts/t778-ffi-hooks-ffitype/entry.toml) | 1 |
| [`c4001-hook-t468-log-string-defined`](c4001-hook-t468-log-string-defined/end.toml) | `open` | [`kk:t851-io-log-string-not-total`](../texts/t851-io-log-string-not-total/entry.toml) | 1 + default |
| [`c4002-hook-t524-log-string-dotk-declared`](c4002-hook-t524-log-string-dotk-declared/end.toml) | `finals` | [`kk:t453-k-kitem-sort-hooks`](../texts/t453-k-kitem-sort-hooks/entry.toml) | 1 |
| [`c4890-iojunk2-logstring-not-admitted`](c4890-iojunk2-logstring-not-admitted/end.toml) | `finals` | [`kk:t104-kseq-attributes`](../texts/t104-kseq-attributes/entry.toml) | 1 |
| [`c5907-krules2-k170-kseq-unnamed-cycle-ground`](c5907-krules2-k170-kseq-unnamed-cycle-ground/end.toml) | `open` | [`kk:t104-kseq-attributes`](../texts/t104-kseq-attributes/entry.toml) | 1 + default |
| [`c9560-equation-nested-ite-taken`](c9560-equation-nested-ite-taken/end.toml) | `finals` | [`kk:t195-ite-other-sort`](../texts/t195-ite-other-sort/entry.toml) | 1 |
| [`c997-kdworld-t296-total-unnamed`](c997-kdworld-t296-total-unnamed/end.toml) | `finals` | [`kk:t775-kreflection-world`](../texts/t775-kreflection-world/entry.toml) | 1 |
| [`c998-kdworld-t778-free-unit`](c998-kdworld-t778-free-unit/end.toml) | `finals` | [`kk:t104-kseq-attributes`](../texts/t104-kseq-attributes/entry.toml) | 1 |

</details>

## other

_148 controls._

<details>
<summary>Show all 148 `other` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c10150-t201-bitrange-absent-sentence-held-applied`](c10150-t201-bitrange-absent-sentence-held-applied/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c10151-t31-div-zero-absent-sentence-held-applied`](c10151-t31-div-zero-absent-sentence-held-applied/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c10450-held-dv-sibling-after-step`](c10450-held-dv-sibling-after-step/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c10658-t423-tdiv-held-dv-beside-kept-sentence`](c10658-t423-tdiv-held-dv-beside-kept-sentence/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c10856-conjread-hook-part-decides`](c10856-conjread-hook-part-decides/end.toml) | `finals` | — | 1 |
| [`c11466-left-image-commuted-order`](c11466-left-image-commuted-order/end.toml) | `finals` | — | 1 |
| [`c11469-width-injective-payload`](c11469-width-injective-payload/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c11470-width-injective-payload-twin`](c11470-width-injective-payload-twin/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c11754-held-app-one-value-variable-second`](c11754-held-app-one-value-variable-second/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c12419-attr-form-width-rule-simplification-sort-parameter`](c12419-attr-form-width-rule-simplification-sort-parameter/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c12420-attr-form-width-rule-owise-payload`](c12420-attr-form-width-rule-owise-payload/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c12421-attr-form-width-sort-dv-payload`](c12421-attr-form-width-sort-dv-payload/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c12422-attr-form-width-symbol-overload-one-argument`](c12422-attr-form-width-symbol-overload-one-argument/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c12430-attr-form-element-sort-parameter-beside-declared`](c12430-attr-form-element-sort-parameter-beside-declared/end.toml) | `open` | — | 1 + default |
| [`c12436-attr-unread-list-equality-simplification-sort-parameter`](c12436-attr-unread-list-equality-simplification-sort-parameter/end.toml) | `finals` | — | 1 |
| [`c12716-kind-written-fact-or-empty-union-first`](c12716-kind-written-fact-or-empty-union-first/end.toml) | `finals` | `kk:t745-propositional-connectives-` | 1 |
| [`c12722-priority-on-union-copy-left`](c12722-priority-on-union-copy-left/end.toml) | `unsupported` | `kk:t745-propositional-connectives-` | 1 |
| [`c12723-priority-on-wrapped-rewrites`](c12723-priority-on-wrapped-rewrites/end.toml) | `unsupported` | `kk:t745-propositional-connectives-` | 1 |
| [`c12724-priority-on-union-unit-left`](c12724-priority-on-union-unit-left/end.toml) | `unsupported` | `kk:t745-propositional-` | 1 |
| [`c12804-hook-form-sort-parameter-dv`](c12804-hook-form-sort-parameter-dv/end.toml) | `open` | — | 1 + default |
| [`c12807-hook-form-exact-twice`](c12807-hook-form-exact-twice/end.toml) | `finals` | — | 1 |
| [`c12808-hook-form-two-strings-total`](c12808-hook-form-two-strings-total/end.toml) | `finals` | — | 1 |
| [`c12809-hook-form-exact-beside-no-argument`](c12809-hook-form-exact-beside-no-argument/end.toml) | `finals` | — | 1 |
| [`c12810-hook-form-sort-parameter-total`](c12810-hook-form-sort-parameter-total/end.toml) | `finals` | — | 1 |
| [`c12812-hook-form-exact-beside-foreign-two-strings`](c12812-hook-form-exact-beside-foreign-two-strings/end.toml) | `finals` | — | 1 |
| [`c12815-hook-form-no-argument-fn-equation`](c12815-hook-form-no-argument-fn-equation/end.toml) | `finals` | — | 1 |
| [`c12817-hook-form-two-strings-fn-equation`](c12817-hook-form-two-strings-fn-equation/end.toml) | `finals` | — | 1 |
| [`c12884-unmarked-implies-top-left`](c12884-unmarked-implies-top-left/end.toml) | `finals` | `kk:t02-step-` | 1 |
| [`c12890-priority-on-one-operand-or-left`](c12890-priority-on-one-operand-or-left/end.toml) | `unsupported` | `kk:t745-propositional-connectives-` | 1 |
| [`c12902-width-macro-payload`](c12902-width-macro-payload/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c12903-alias-attr-one-value-unselected`](c12903-alias-attr-one-value-unselected/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c12904-kept-free-macro-payload`](c12904-kept-free-macro-payload/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c12911-list-equation-owise-payload-applied`](c12911-list-equation-owise-payload-applied/end.toml) | `finals` | — | 1 |
| [`c12915-kept-free-macro-root`](c12915-kept-free-macro-root/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c135-kd400-one-value-unselected`](c135-kd400-one-value-unselected/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c1400-rangebuf-rangemap-in-keys-or-default`](c1400-rangebuf-rangemap-in-keys-or-default/end.toml) | `finals` | `kk:t798-hookless-library-sort-` | 1 |
| [`c30-h0-int-not-literal`](c30-h0-int-not-literal/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c32-h0b-int-empty`](c32-h0b-int-empty/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c3599-param3-t456-size-beyond-bound`](c3599-param3-t456-size-beyond-bound/end.toml) | `open` | `kk:t456-list-mint-variants-` | 1 + default |
| [`c4101-kdjson1-t805-lone-surrogate-escape-valid`](c4101-kdjson1-t805-lone-surrogate-escape-valid/end.toml) | `finals` | `kk:t798-hookless-` | 1 |
| [`c4102-kdjson1-t805-past-binary64-valid`](c4102-kdjson1-t805-past-binary64-valid/end.toml) | `finals` | `kk:t798-hookless-` | 1 |
| [`c4103-kdjson1-t838-nested-nan-invalid`](c4103-kdjson1-t838-nested-nan-invalid/end.toml) | `finals` | `kk:t798-hookless-library-sort-` | 1 |
| [`c4104-kdjson1-t838-trailing-comma-invalid`](c4104-kdjson1-t838-trailing-comma-invalid/end.toml) | `finals` | `kk:t798-hookless-library-sort-` | 1 |
| [`c4105-kdjson1-t838-nul-then-text-invalid`](c4105-kdjson1-t838-nul-then-text-invalid/end.toml) | `finals` | `kk:t798-hookless-library-sort-` | 1 |
| [`c4381-ctorprem3-nojunk-aside-value-stands`](c4381-ctorprem3-nojunk-aside-value-stands/end.toml) | `finals` | — | 1 |
| [`c44-h1-bool-not-literal`](c44-h1-bool-not-literal/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c442-param-inj-unwritten-pair`](c442-param-inj-unwritten-pair/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c4852-fnmeet-requires-differ-value`](c4852-fnmeet-requires-differ-value/end.toml) | `finals` | — | 1 |
| [`c51-h2-int-hook-lit`](c51-h2-int-hook-lit/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c6287-k224c-projection-free-over-make`](c6287-k224c-projection-free-over-make/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c6289-k224d-nojunk-every-symbol-listed-over-make`](c6289-k224d-nojunk-every-symbol-listed-over-make/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c6293-k224e-hooked-total-facts-free-over-make`](c6293-k224e-hooked-total-facts-free-over-make/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c6296-k224f-bool-oneway-no-apart-free-over-make`](c6296-k224f-bool-oneway-no-apart-free-over-make/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c6313-survkill-t405-no-width-non-function`](c6313-survkill-t405-no-width-non-function/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c6319-k224g-ctor-nojunk-whole-free-over-make`](c6319-k224g-ctor-nojunk-whole-free-over-make/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c6954-mintcensus3-t423-held-start-unrelated-subsort`](c6954-mintcensus3-t423-held-start-unrelated-subsort/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c7000-survmiss-t356-make-in-range-after-step`](c7000-survmiss-t356-make-in-range-after-step/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c7306-readord-nojunk-list-flat`](c7306-readord-nojunk-list-flat/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c7307-readord-nojunk-list-nested`](c7307-readord-nojunk-list-nested/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c7683-endkind3-split-stated-nested-and`](c7683-endkind3-split-stated-nested-and/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c7684-endkind3-split-stated-equality-reversed`](c7684-endkind3-split-stated-equality-reversed/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c7685-endkind4-param-element-no-unit`](c7685-endkind4-param-element-no-unit/end.toml) | `unwritable` | `kk:t356-list-off-range (1)` | 1 |
| [`c7717-hooks4-int-shl-past-host-box`](c7717-hooks4-int-shl-past-host-box/end.toml) | `finals` | `kk:t200-int-shift` | 1 |
| [`c7740-naming-r4name01-axiom-sortvar-same`](c7740-naming-r4name01-axiom-sortvar-same/end.toml) | `finals` | `kk:t02-rewrite-step` | 1 |
| [`c7741-naming-r4name01-axiom-sortvar-renamed`](c7741-naming-r4name01-axiom-sortvar-renamed/end.toml) | `finals` | `kk:t02-rewrite-step` | 1 |
| [`c7744-naming-r4name04-element-writer-a`](c7744-naming-r4name04-element-writer-a/end.toml) | `finals` | `kk:t107-symbol-renaming` | 1 |
| [`c7745-naming-r4name04-element-writer-z`](c7745-naming-r4name04-element-writer-z/end.toml) | `finals` | `kk:t107-symbol-renaming` | 1 |
| [`c7750-naming-r4name07-imports-u-v`](c7750-naming-r4name07-imports-u-v/end.toml) | `finals` | `kk:t02-rewrite-step` | 1 |
| [`c7751-naming-r4name07-imports-v-u`](c7751-naming-r4name07-imports-v-u/end.toml) | `finals` | `kk:t02-rewrite-step` | 1 |
| [`c7936-endkind5-held-app-nested-apart`](c7936-endkind5-held-app-nested-apart/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c8111-naming4-nested-left`](c8111-naming4-nested-left/end.toml) | `finals` | — | 1 |
| [`c8112-naming4-nested-right`](c8112-naming4-nested-right/end.toml) | `finals` | — | 1 |
| [`c8113-naming4-overload-cycle`](c8113-naming4-overload-cycle/end.toml) | `finals` | — | 1 |
| [`c8114-naming4-injected-generator`](c8114-naming4-injected-generator/end.toml) | `finals` | — | 1 |
| [`c8115-naming4-mid-generator`](c8115-naming4-mid-generator/end.toml) | `finals` | — | 1 |
| [`c8116-naming4-inverse-duplicate`](c8116-naming4-inverse-duplicate/end.toml) | `finals` | — | 1 |
| [`c8117-naming4-inverse-swapped`](c8117-naming4-inverse-swapped/end.toml) | `finals` | — | 1 |
| [`c8664-burn-coll-dv-other-sort`](c8664-burn-coll-dv-other-sort/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c8800-normread-coll-02-a`](c8800-normread-coll-02-a/end.toml) | `finals` | — | 1 |
| [`c8801-normread-coll-02-b`](c8801-normread-coll-02-b/end.toml) | `finals` | — | 1 |
| [`c8802-normread-coll-03-a`](c8802-normread-coll-03-a/end.toml) | `finals` | — | 1 |
| [`c8803-normread-coll-03-b`](c8803-normread-coll-03-b/end.toml) | `finals` | — | 1 |
| [`c8806-normread-coll-05-a`](c8806-normread-coll-05-a/end.toml) | `finals` | — | 1 |
| [`c8807-normread-coll-05-b`](c8807-normread-coll-05-b/end.toml) | `finals` | — | 1 |
| [`c8808-normread-coll-06-a`](c8808-normread-coll-06-a/end.toml) | `finals` | — | 1 |
| [`c8809-normread-coll-06-b`](c8809-normread-coll-06-b/end.toml) | `finals` | — | 1 |
| [`c8810-normread-r10-host-02-a`](c8810-normread-r10-host-02-a/end.toml) | `finals` | — | 1 |
| [`c8811-normread-r10-host-02-b`](c8811-normread-r10-host-02-b/end.toml) | `finals` | — | 1 |
| [`c8812-normread-r10-host-03-a`](c8812-normread-r10-host-03-a/end.toml) | `finals` | — | 1 |
| [`c8813-normread-r10-host-03-b`](c8813-normread-r10-host-03-b/end.toml) | `finals` | — | 1 |
| [`c8814-normread-r10-host-04-a`](c8814-normread-r10-host-04-a/end.toml) | `finals` | — | 1 |
| [`c8815-normread-r10-host-04-b`](c8815-normread-r10-host-04-b/end.toml) | `finals` | — | 1 |
| [`c8816-normread-r10eq-03-a`](c8816-normread-r10eq-03-a/end.toml) | `open` | — | 1 + default |
| [`c8817-normread-r10eq-03-b`](c8817-normread-r10eq-03-b/end.toml) | `open` | — | 1 + default |
| [`c8818-normread-r10eq-04-a`](c8818-normread-r10eq-04-a/end.toml) | `finals` | — | 1 |
| [`c8819-normread-r10eq-04-b`](c8819-normread-r10eq-04-b/end.toml) | `finals` | — | 1 |
| [`c8820-normread-r10eq-05-a`](c8820-normread-r10eq-05-a/end.toml) | `finals` | — | 1 |
| [`c8821-normread-r10eq-05-b`](c8821-normread-r10eq-05-b/end.toml) | `finals` | — | 1 |
| [`c8823-normread-int-declared-later`](c8823-normread-int-declared-later/end.toml) | `finals` | — | 1 |
| [`c8831-normread2-union-a`](c8831-normread2-union-a/end.toml) | `finals` | — | 1 |
| [`c8832-normread2-union-b`](c8832-normread2-union-b/end.toml) | `finals` | — | 1 |
| [`c8833-normread2-identity-a`](c8833-normread2-identity-a/end.toml) | `finals` | — | 1 |
| [`c8834-normread2-identity-b`](c8834-normread2-identity-b/end.toml) | `finals` | — | 1 |
| [`c8835-normread2-oneway-a`](c8835-normread2-oneway-a/end.toml) | `finals` | — | 1 |
| [`c8836-normread2-oneway-b`](c8836-normread2-oneway-b/end.toml) | `finals` | — | 1 |
| [`c8837-normread2-startunit-a`](c8837-normread2-startunit-a/end.toml) | `finals` | — | 1 |
| [`c8838-normread2-startunit-b`](c8838-normread2-startunit-b/end.toml) | `finals` | — | 1 |
| [`c8839-normread2-ensures`](c8839-normread2-ensures/end.toml) | `finals` | — | 1 |
| [`c8840-normread2-empty`](c8840-normread2-empty/end.toml) | `finals` | — | 1 |
| [`c8841-normread2-unranked`](c8841-normread2-unranked/end.toml) | `finals` | — | 1 |
| [`c8960-naming5-shared-sort-name`](c8960-naming5-shared-sort-name/end.toml) | `finals` | — | 1 |
| [`c9107-r12fix-union-total`](c9107-r12fix-union-total/end.toml) | `finals` | — | 1 |
| [`c9110-r12fix-same-test`](c9110-r12fix-same-test/end.toml) | `finals` | — | 1 |
| [`c9111-r12fix-reprinted-test`](c9111-r12fix-reprinted-test/end.toml) | `finals` | — | 1 |
| [`c9113-r12fix-union-partial`](c9113-r12fix-union-partial/end.toml) | `finals` | — | 1 |
| [`c9130-normread3-fixed`](c9130-normread3-fixed/end.toml) | `finals` | — | 1 |
| [`c9131-normread3-shadow`](c9131-normread3-shadow/end.toml) | `finals` | — | 1 |
| [`c9134-normread3-result`](c9134-normread3-result/end.toml) | `finals` | — | 1 |
| [`c9135-normread3-false`](c9135-normread3-false/end.toml) | `finals` | — | 1 |
| [`c9139-normread3-mint`](c9139-normread3-mint/end.toml) | `finals` | — | 1 |
| [`c9140-normread3-mint-reprint`](c9140-normread3-mint-reprint/end.toml) | `finals` | — | 1 |
| [`c9141-normread3-float`](c9141-normread3-float/end.toml) | `finals` | — | 1 |
| [`c9142-normread3-priority`](c9142-normread3-priority/end.toml) | `finals` | — | 1 |
| [`c9202-r13sound-growing-ensures`](c9202-r13sound-growing-ensures/end.toml) | `finals` | — | 1 |
| [`c9203-r13sound-growing-total`](c9203-r13sound-growing-total/end.toml) | `finals` | — | 1 |
| [`c9204-r13sound-foreign-unit`](c9204-r13sound-foreign-unit/end.toml) | `finals` | — | 1 + default |
| [`c9205-r13sound-set-unit`](c9205-r13sound-set-unit/end.toml) | `finals` | — | 1 |
| [`c9206-r13sound-unnamed-image`](c9206-r13sound-unnamed-image/end.toml) | `finals` | — | 1 |
| [`c9210-r13sound-growing-sibling`](c9210-r13sound-growing-sibling/end.toml) | `finals` | — | 1 |
| [`c9211-r13sound-constant-sibling`](c9211-r13sound-constant-sibling/end.toml) | `finals` | — | 1 |
| [`c9270-boundary3-claim`](c9270-boundary3-claim/end.toml) | `finals` | — | 1 |
| [`c9271-boundary3-payload`](c9271-boundary3-payload/end.toml) | `finals` | — | 1 |
| [`c9302-r13det-image`](c9302-r13det-image/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c9303-r13det-image-reprint`](c9303-r13det-image-reprint/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c9304-r13det-ite`](c9304-r13det-ite/end.toml) | `finals` | — | 1 |
| [`c9305-r13det-ite-reprint`](c9305-r13det-ite-reprint/end.toml) | `finals` | — | 1 |
| [`c9306-r13det-width`](c9306-r13det-width/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c9307-r13det-width-reprint`](c9307-r13det-width-reprint/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c9312-r13det-image-source`](c9312-r13det-image-source/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c9313-r13det-ite-else`](c9313-r13det-ite-else/end.toml) | `finals` | — | 1 |
| [`c9314-r13det-width-metadata`](c9314-r13det-width-metadata/end.toml) | `undetermined` | `kk:t423-unstated-fact-conditional-end (7)` | 1 |
| [`c9661-overload-axiom-commuted-function-value`](c9661-overload-axiom-commuted-function-value/end.toml) | `finals` | `kk:t746-definedness-equality-` | 1 |
| [`c9662-overload-axiom-both-orders-even-inverts`](c9662-overload-axiom-both-orders-even-inverts/end.toml) | `finals` | `kk:t746-definedness-equality-` | 1 |
| [`c9664-overload-axiom-forall-closed-function-value`](c9664-overload-axiom-forall-closed-function-value/end.toml) | `finals` | — | 1 |
| [`c9665-overload-axiom-forall-closed-commuted-function-value`](c9665-overload-axiom-forall-closed-commuted-function-value/end.toml) | `finals` | `kk:t746-definedness-equality-` | 1 |
| [`c9855-representative-injection-side-read-commuted`](c9855-representative-injection-side-read-commuted/end.toml) | `finals` | — | 1 |
| [`c9857-held-class-growing-first`](c9857-held-class-growing-first/end.toml) | `finals` | — | 1 |
| [`c9859-held-value-over-premise-stop-b`](c9859-held-value-over-premise-stop-b/end.toml) | `finals` | — | 1 |

</details>

## priority

_127 controls._

<details>
<summary>Show all 127 `priority` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c1-t409-alone`](c1-t409-alone/end.toml) | `finals` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 |
| [`c10-t211-owise-premise`](c10-t211-owise-premise/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10301-t409-empty-tie-beside-cycle-ticket`](c10301-t409-empty-tie-beside-cycle-ticket/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c10302-t409-empty-functional-beside-cycle-ticket`](c10302-t409-empty-functional-beside-cycle-ticket/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c10400-left-and-top-equality-only-value`](c10400-left-and-top-equality-only-value/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10708-owedfix-kind-written-left-implies-step`](c10708-owedfix-kind-written-left-implies-step/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10850-conjread-conjunction-premise`](c10850-conjread-conjunction-premise/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10851-conjread-nested-premise`](c10851-conjread-nested-premise/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10853-conjread-split-beside-owise`](c10853-conjread-split-beside-owise/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10854-conjread-bare-conjunction`](c10854-conjread-bare-conjunction/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10873-lhs-function-equation-value-matched`](c10873-lhs-function-equation-value-matched/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10880-lhs-function-stated-equation-value-matched`](c10880-lhs-function-stated-equation-value-matched/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10881-lhs-function-stated-equation-value-apart`](c10881-lhs-function-stated-equation-value-apart/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10882-lhs-function-constant-unnumbered-priority-apart`](c10882-lhs-function-constant-unnumbered-priority-apart/end.toml) | `finals` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 |
| [`c10965-retryprem-ground-left-negated-premise-variable`](c10965-retryprem-ground-left-negated-premise-variable/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10969-retryprem-ctor-left-negated-premise-variable`](c10969-retryprem-ctor-left-negated-premise-variable/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c10972-retryprem-premise-term-reads-loose-binding`](c10972-retryprem-premise-term-reads-loose-binding/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c11-t210-tie-agrees`](c11-t210-tie-agrees/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c11100-written-equality-one-value-argument`](c11100-written-equality-one-value-argument/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c11101-written-equality-one-value-premise`](c11101-written-equality-one-value-premise/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c11102-application-value-argument-defined`](c11102-application-value-argument-defined/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c11105-equation-argument-owise-sibling-apart`](c11105-equation-argument-owise-sibling-apart/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c12-t03-false-ensures`](c12-t03-false-ensures/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c120-kdprio-t424-above-200`](c120-kdprio-t424-above-200/end.toml) | `open` | [`kk:t424-rewrite-owise-beside-another-priority`](../texts/t424-rewrite-owise-beside-another-priority/entry.toml) | 1 + default |
| [`c121-kdprio-owise-above-two`](c121-kdprio-owise-above-two/end.toml) | `open` | [`kk:t410-two-priority-attributes`](../texts/t410-two-priority-attributes/entry.toml) | 1 + default |
| [`c122-kdefaults-t425-above-200`](c122-kdefaults-t425-above-200/end.toml) | `open` | [`kk:t425-eq-owise-beside-another-priority`](../texts/t425-eq-owise-beside-another-priority/entry.toml) | 1 + default |
| [`c12435-attr-unread-list-equality-owise-payload`](c12435-attr-unread-list-equality-owise-payload/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c1266-kreadctor3-t12-ctor-equation-value`](c1266-kreadctor3-t12-ctor-equation-value/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c12708-comm-function-equation-mirrored-and-top`](c12708-comm-function-equation-mirrored-and-top/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c12727-plain-meet-sole-source`](c12727-plain-meet-sole-source/end.toml) | `finals/open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 2 + default |
| [`c12842-recursion-under-function-depth-eight`](c12842-recursion-under-function-depth-eight/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c12843-recursion-under-function-depth-sixteen`](c12843-recursion-under-function-depth-sixteen/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c1286-kreadctor4-t12-ctor-equation-decides-start`](c1286-kreadctor4-t12-ctor-equation-decides-start/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c12860-recursion-under-function-depth-three`](c12860-recursion-under-function-depth-three/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c12861-recursion-equal-arguments-depth-two`](c12861-recursion-equal-arguments-depth-two/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c1287-kreadctor4-t423-ctor-equation-decides-left`](c1287-kreadctor4-t423-ctor-equation-decides-left/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c129-t409-nomodel-ids-differ`](c129-t409-nomodel-ids-differ/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c12905-bare-equality-unmarked`](c12905-bare-equality-unmarked/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c12906-bare-equality-owise`](c12906-bare-equality-owise/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c12907-bare-equality-priority`](c12907-bare-equality-priority/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c12910-list-equation-unmarked-applied`](c12910-list-equation-unmarked-applied/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c16-t214-nonexec`](c16-t214-nonexec/end.toml) | `open` | [`kk:t214-eq-nonexec-owise`](../texts/t214-eq-nonexec-owise/entry.toml) | 1 + default |
| [`c1731-kdv4-t409-plus-numeral`](c1731-kdv4-t409-plus-numeral/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c1732-kdv4-t409-minus-zero`](c1732-kdv4-t409-minus-zero/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c181-tie-empty-beside-empty`](c181-tie-empty-beside-empty/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c185-t409-rule-orders-differ`](c185-t409-rule-orders-differ/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c1993-kreadctor5-t12-ctor-equation-stands-final`](c1993-kreadctor5-t12-ctor-equation-stands-final/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c2-t410-alone`](c2-t410-alone/end.toml) | `finals` | [`kk:t410-two-priority-attributes`](../texts/t410-two-priority-attributes/entry.toml) | 1 |
| [`c20-ends-undecided`](c20-ends-undecided/end.toml) | `unsupported` | [`kk:t425-eq-owise-beside-another-priority`](../texts/t425-eq-owise-beside-another-priority/entry.toml) | 1 + default |
| [`c2066-kreadctor6-t12-premise-unevaluated-decides`](c2066-kreadctor6-t12-premise-unevaluated-decides/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c2068-kreadctor6-t12-premise-reading-bears`](c2068-kreadctor6-t12-premise-reading-bears/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c21-t409-equation`](c21-t409-equation/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c23-bare-equals-value`](c23-bare-equals-value/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c3-t410-outside`](c3-t410-outside/end.toml) | `finals` | [`kk:t410-two-priority-attributes`](../texts/t410-two-priority-attributes/entry.toml) | 1 |
| [`c36-h0b-priority-empty`](c36-h0b-priority-empty/end.toml) | `finals` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 |
| [`c3624-rename3-attr-eq-escape`](c3624-rename3-attr-eq-escape/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c37-t425-ends-differ`](c37-t425-ends-differ/end.toml) | `open` | [`kk:t425-eq-owise-beside-another-priority`](../texts/t425-eq-owise-beside-another-priority/entry.toml) | 1 + default |
| [`c38-t424-ends-differ`](c38-t424-ends-differ/end.toml) | `open` | [`kk:t424-rewrite-owise-beside-another-priority`](../texts/t424-rewrite-owise-beside-another-priority/entry.toml) | 1 + default |
| [`c3990-nomodelset-t409-one-class-unnamed`](c3990-nomodelset-t409-one-class-unnamed/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4-t424-alone`](c4-t424-alone/end.toml) | `finals` | [`kk:t424-rewrite-owise-beside-another-priority`](../texts/t424-rewrite-owise-beside-another-priority/entry.toml) | 1 |
| [`c4055-audit5-eq-right-head-not-equality`](c4055-audit5-eq-right-head-not-equality/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c4451-priority-escape-orders-rules`](c4451-priority-escape-orders-rules/end.toml) | `finals` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 |
| [`c4460-singlesb-t836-c-beside-t210`](c4460-singlesb-t836-c-beside-t210/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4461-singlesb-t836-a-beside-t210`](c4461-singlesb-t836-a-beside-t210/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4464-singlesb2-t836-c-functional-attribute`](c4464-singlesb2-t836-c-functional-attribute/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c4465-singlesb2-t210-owise-empty-tie`](c4465-singlesb2-t210-owise-empty-tie/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4466-singlesb3-owise-tie-apart-union`](c4466-singlesb3-owise-tie-apart-union/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4546-wholeinj-point-rest-implies-value`](c4546-wholeinj-point-rest-implies-value/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c4820-worseunion2-ticket-then-nomodels`](c4820-worseunion2-ticket-then-nomodels/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4821-worseunion2-nomodels-then-ticket`](c4821-worseunion2-nomodels-then-ticket/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4831-whole836-owise-unapplied-nomodel`](c4831-whole836-owise-unapplied-nomodel/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4832-whole836-owise-no-point-ticket`](c4832-whole836-owise-no-point-ticket/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c4843-kundecl-t04-owise-after-default`](c4843-kundecl-t04-owise-after-default/end.toml) | `finals` | [`kk:t04-rule-priority-owise`](../texts/t04-rule-priority-owise/entry.toml) | 1 |
| [`c4872-c10reads2-nested-onepoint`](c4872-c10reads2-nested-onepoint/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c4873-c10reads3-count-nested-onepoint`](c4873-c10reads3-count-nested-onepoint/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c5113-port2-equation-to-empty-equation-functional-alone`](c5113-port2-equation-to-empty-equation-functional-alone/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c5550-eqoneway-prio-premise-below-not-one-way`](c5550-eqoneway-prio-premise-below-not-one-way/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c5750-n1c-t409-plus-numeral-inside`](c5750-n1c-t409-plus-numeral-inside/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c6-t424-6-inside`](c6-t424-6-inside/end.toml) | `open` | [`kk:t410-two-priority-attributes`](../texts/t410-two-priority-attributes/entry.toml) | 1 + default |
| [`c6802-acread-t836-c-functional-attribute-ac`](c6802-acread-t836-c-functional-attribute-ac/end.toml) | `open` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 + default |
| [`c6905-eqprio-hook-equality-priority-withdrawn`](c6905-eqprio-hook-equality-priority-withdrawn/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c6906-eqprio-hook-anywhere-priority-mark`](c6906-eqprio-hook-anywhere-priority-mark/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c6908-eqprio2-two-splits-equality-withdrawn`](c6908-eqprio2-two-splits-equality-withdrawn/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c6909-eqprio2-cc-duplicate-same-order`](c6909-eqprio2-cc-duplicate-same-order/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c7-t425-disjoint`](c7-t425-disjoint/end.toml) | `finals` | [`kk:t425-eq-owise-beside-another-priority`](../texts/t425-eq-owise-beside-another-priority/entry.toml) | 1 |
| [`c72-nomodel-ids-differ`](c72-nomodel-ids-differ/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c73-nomodel-ids-differ-swapped`](c73-nomodel-ids-differ-swapped/end.toml) | `nomodel` | [`kk:t210-eq-several-owise`](../texts/t210-eq-several-owise/entry.toml) | 1 |
| [`c7603-endkind-und-held-dv-constant-head`](c7603-endkind-und-held-dv-constant-head/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c7605-endkind-ref-t409-next-sentence`](c7605-endkind-ref-t409-next-sentence/end.toml) | `finals` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 |
| [`c7609-eqend-unstated-loop`](c7609-eqend-unstated-loop/end.toml) | `finals` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 |
| [`c7670-endkind2-eq-top-owise-union`](c7670-endkind2-eq-top-owise-union/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c7671-endkind2-eq-top-priority-restricted`](c7671-endkind2-eq-top-priority-restricted/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c7675-endkind2-eq-top-restricted-value`](c7675-endkind2-eq-top-restricted-value/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c7678-eqend-union-withdrawn`](c7678-eqend-union-withdrawn/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c7700-eqprio2-cc-duplicate-swapped-order`](c7700-eqprio2-cc-duplicate-swapped-order/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c795-resid-defined-kept-by-ite`](c795-resid-defined-kept-by-ite/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c8-t425-ends-agree`](c8-t425-ends-agree/end.toml) | `finals` | [`kk:t425-eq-owise-beside-another-priority`](../texts/t425-eq-owise-beside-another-priority/entry.toml) | 1 |
| [`c8000-ctlland-audit4-implies-and-top-unread`](c8000-ctlland-audit4-implies-and-top-unread/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c8023-ctlland-unreadeq-unread-beside-equation-ignored`](c8023-ctlland-unreadeq-unread-beside-equation-ignored/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c8024-ctlland-unreadeq2-and-top-body-unread`](c8024-ctlland-unreadeq2-and-top-body-unread/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c8056-ctlland-forcedeq-written-dropped`](c8056-ctlland-forcedeq-written-dropped/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c8517-burneq-cover-overridden`](c8517-burneq-cover-overridden/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c8830-normread2-priority`](c8830-normread2-priority/end.toml) | `open` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 + default |
| [`c8990-r11fix-anywhere-function`](c8990-r11fix-anywhere-function/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c8991-r11fix-anywhere-left`](c8991-r11fix-anywhere-left/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9-t425-two-priorities`](c9-t425-two-priorities/end.toml) | `open` | [`kk:t410-two-priority-attributes`](../texts/t410-two-priority-attributes/entry.toml) | 1 + default |
| [`c9458-growing-sibling-many-equations`](c9458-growing-sibling-many-equations/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9468-ranked-equation-conclusion-wrapped-fact-first`](c9468-ranked-equation-conclusion-wrapped-fact-first/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9469-ranked-equation-conclusion-wrapped-fact-last`](c9469-ranked-equation-conclusion-wrapped-fact-last/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9470-ranked-equation-implication-wrapped-fact-first`](c9470-ranked-equation-implication-wrapped-fact-first/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9471-ranked-equation-implication-wrapped-fact-last`](c9471-ranked-equation-implication-wrapped-fact-last/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9520-wide-equalities-one-head`](c9520-wide-equalities-one-head/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9521-wide-equalities-many-heads`](c9521-wide-equalities-many-heads/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9522-wide-equality-chain-congruence`](c9522-wide-equality-chain-congruence/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9523-equality-nested-congruence`](c9523-equality-nested-congruence/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9524-equality-depth-congruence`](c9524-equality-depth-congruence/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9525-equality-class-merged-twice`](c9525-equality-class-merged-twice/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9526-equality-larger-class-merged-again`](c9526-equality-larger-class-merged-again/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9540-equation-concrete-smt-lemma-taken`](c9540-equation-concrete-smt-lemma-taken/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9541-equation-concrete-owise-pair-taken`](c9541-equation-concrete-owise-pair-taken/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9542-equation-preserves-definedness-pair-taken`](c9542-equation-preserves-definedness-pair-taken/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9544-memo-function-applied-twice`](c9544-memo-function-applied-twice/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9545-equation-symbolic-ground-taken`](c9545-equation-symbolic-ground-taken/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9800-unordered-equation-mirrored-same-test`](c9800-unordered-equation-mirrored-same-test/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9801-unordered-equation-mirrored-reprinted-test`](c9801-unordered-equation-mirrored-reprinted-test/end.toml) | `finals` | [`kk:t12-eq-priority-owise`](../texts/t12-eq-priority-owise/entry.toml) | 1 |
| [`c9843-equation-spellings-long-first`](c9843-equation-spellings-long-first/end.toml) | `finals` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 |
| [`c9844-equation-spellings-short-first`](c9844-equation-spellings-short-first/end.toml) | `finals` | [`kk:t409-priority-not-numeral`](../texts/t409-priority-not-numeral/entry.toml) | 1 |

</details>

## sorts

_165 controls._

<details>
<summary>Show all 165 `sorts` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c10600-law-member-itself-against-injection`](c10600-law-member-itself-against-injection/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10601-law-member-itself-against-constructor`](c10601-law-member-itself-against-constructor/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10602-law-general-member-against-constructor`](c10602-law-general-member-against-constructor/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10603-law-general-uncovered-commuted-covered`](c10603-law-general-uncovered-commuted-covered/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10604-law-general-covered-against-injection`](c10604-law-general-covered-against-injection/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10605-unit-member-general-pattern-unit-term`](c10605-unit-member-general-pattern-unit-term/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10606-law-general-cycle-member-unstated`](c10606-law-general-cycle-member-unstated/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10607-law-member-itself-injectivity`](c10607-law-member-itself-injectivity/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10608-law-general-plain-leaf-injectivity`](c10608-law-general-plain-leaf-injectivity/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10609-law-general-injective-leaf`](c10609-law-general-injective-leaf/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c10610-law-general-injective-leaf-diagonal`](c10610-law-general-injective-leaf-diagonal/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c1062-sort-id-kvar-token`](c1062-sort-id-kvar-token/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c1063-sort-library-constructor-sorts`](c1063-sort-library-constructor-sorts/end.toml) | `finals` | [`kk:t772-stream-sort`](../texts/t772-stream-sort/entry.toml) | 1 |
| [`c1065-sort-io-result-sorts`](c1065-sort-io-result-sorts/end.toml) | `open` | [`kk:t770-io-result-error-sorts`](../texts/t770-io-result-error-sorts/entry.toml) | 1 + default |
| [`c113-t407-not-meet-closed`](c113-t407-not-meet-closed/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c11784-inverse-factor-premise-variable-second`](c11784-inverse-factor-premise-variable-second/end.toml) | `open` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 + default |
| [`c12400-attr-form-overload-top-sort-parameter`](c12400-attr-form-overload-top-sort-parameter/end.toml) | `finals` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 |
| [`c12401-attr-form-overload-top-sort-parameter-twin`](c12401-attr-form-overload-top-sort-parameter-twin/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c12402-attr-form-overload-equation-sort-parameter`](c12402-attr-form-overload-equation-sort-parameter/end.toml) | `finals` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 |
| [`c12403-attr-form-overload-equation-sort-parameter-twin`](c12403-attr-form-overload-equation-sort-parameter-twin/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c12418-attr-form-setvar-symbol-overload-sort-parameter`](c12418-attr-form-setvar-symbol-overload-sort-parameter/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c12973-kore-lean-supersort-collapse-satisfiable-fn`](c12973-kore-lean-supersort-collapse-satisfiable-fn/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c1341-t842-pair-bound-not-forall-nomodel`](c1341-t842-pair-bound-not-forall-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c1342-t842-term-bound-exists-apart-nomodel`](c1342-t842-term-bound-exists-apart-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c1616-kdt493ctl-t330-plusexp-overload`](c1616-kdt493ctl-t330-plusexp-overload/end.toml) | `nomodel` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c1881-kdjsoninj-t332-even-inverts`](c1881-kdjsoninj-t332-even-inverts/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c1940-kdv2-t332-odd-terms-only`](c1940-kdv2-t332-odd-terms-only/end.toml) | `open` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 + default |
| [`c2136-t332fix-q-at-unnamed-int`](c2136-t332fix-q-at-unnamed-int/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c2137-t332fix-odd-rest-splits`](c2137-t332fix-odd-rest-splits/end.toml) | `open` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 + default |
| [`c3980-condnfgaps-unread-apart-nomodel`](c3980-condnfgaps-unread-apart-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c4137-injapart-two-injections-ctor`](c4137-injapart-two-injections-ctor/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c4138-injapart-two-injections-inj-inj`](c4138-injapart-two-injections-inj-inj/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c4139-injapart-two-injections-range-key`](c4139-injapart-two-injections-range-key/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c4281-carrierbound-class-ii-ticket`](c4281-carrierbound-class-ii-ticket/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c4390-injapart4-int-key`](c4390-injapart4-int-key/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c4391-injapart4-non-int-bounds`](c4391-injapart4-non-int-bounds/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c440-param-inj-step`](c440-param-inj-step/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c443-param-inj-triangle`](c443-param-inj-triangle/end.toml) | `finals` | [`kk:t298-inj-triangle-chains`](../texts/t298-inj-triangle-chains/entry.toml) | 1 |
| [`c444-inj-ctor-apart`](c444-inj-ctor-apart/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c445-inj-ctor-cycle`](c445-inj-ctor-cycle/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c446-inj-ctor-overload`](c446-inj-ctor-overload/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c447-inj-ctor-idem`](c447-inj-ctor-idem/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 + default |
| [`c448-inj-ctor-chain`](c448-inj-ctor-chain/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c4500-ovlinj-nojunk-unlisted-inj-nomodel`](c4500-ovlinj-nojunk-unlisted-inj-nomodel/end.toml) | `nomodel` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c4510-c1810end-t330-written-overload-decides`](c4510-c1810end-t330-written-overload-decides/end.toml) | `finals` | [`kk:t330-ovl-fun-ctor`](../texts/t330-ovl-fun-ctor/entry.toml) | 1 |
| [`c4511-t330fix-plusexp-injective-nomodel`](c4511-t330fix-plusexp-injective-nomodel/end.toml) | `nomodel` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c4531-t197written-twin-covered-lower`](c4531-t197written-twin-covered-lower/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4532-t197written-twin-covered-down`](c4532-t197written-twin-covered-down/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4533-t197written-twin-uncovered`](c4533-t197written-twin-uncovered/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4534-t197written-twin-two-injections`](c4534-t197written-twin-two-injections/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4535-t197written-twin-inj2-term`](c4535-t197written-twin-inj2-term/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4536-t197written-twin-ovldown-inj2`](c4536-t197written-twin-ovldown-inj2/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4543-wholeinj-plusexp-injective-unreached-nomodel`](c4543-wholeinj-plusexp-injective-unreached-nomodel/end.toml) | `nomodel` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c4590-njalone-cycle-family`](c4590-njalone-cycle-family/end.toml) | `finals` | [`kk:t192-sort-no-constructor`](../texts/t192-sort-no-constructor/entry.toml) | 1 |
| [`c4591-njalone-apart-forall-nomodel`](c4591-njalone-apart-forall-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c4790-exit1-ng-class-ii-bound-nomodel`](c4790-exit1-ng-class-ii-bound-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c4851-fnmeet-ctor-values-not-apart-value`](c4851-fnmeet-ctor-values-not-apart-value/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c4895-t332ovl-zero-factor-unapplied-nomodel`](c4895-t332ovl-zero-factor-unapplied-nomodel/end.toml) | `nomodel` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c4901-covctrl-t407-family-apart-uncovered`](c4901-covctrl-t407-family-apart-uncovered/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c4920-t396mem-least-member-outside-unstated`](c4920-t396mem-least-member-outside-unstated/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c4921-t396mem-unit-least-member-apart-nomodel`](c4921-t396mem-unit-least-member-apart-nomodel/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4922-t396mem-meet-closed-outside-apart`](c4922-t396mem-meet-closed-outside-apart/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c4924-ovlctrl-member-unwritten-cycle-conditioned`](c4924-ovlctrl-member-unwritten-cycle-conditioned/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4925-ovlctrl-meet-undecided-outside-uncovered`](c4925-ovlctrl-meet-undecided-outside-uncovered/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c4930-wholeinjae-rhs-noconf-covered-value`](c4930-wholeinjae-rhs-noconf-covered-value/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4932-wholeinjae2-rhs-noconf-unit-nomodel`](c4932-wholeinjae2-rhs-noconf-unit-nomodel/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4940-ovlfix-unstated-least-members-written`](c4940-ovlfix-unstated-least-members-written/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4941-ovlfix-unstated-least-injection`](c4941-ovlfix-unstated-least-injection/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4942-ovlfix-unstated-general-outside`](c4942-ovlfix-unstated-general-outside/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4943-ovlfix-unstated-general-least-applies`](c4943-ovlfix-unstated-general-least-applies/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4944-ovlfix-unstated-outside-written`](c4944-ovlfix-unstated-outside-written/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4945-ovlfix-nomeet-least-members-open`](c4945-ovlfix-nomeet-least-members-open/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4946-ovlfix-nomeet-general-outside-open`](c4946-ovlfix-nomeet-general-outside-open/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4947-ovlfix-nomeet-general-least-applies`](c4947-ovlfix-nomeet-general-least-applies/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4949-ovlfix-generalunstated-least-members`](c4949-ovlfix-generalunstated-least-members/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4950-ovlfix2-unstated-noway-least-injection-apart`](c4950-ovlfix2-unstated-noway-least-injection-apart/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4951-ovlfix2-unstated-noway-general-outside-apart`](c4951-ovlfix2-unstated-noway-general-outside-apart/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4952-ovlfix2-meetclosed-least-injection-apart`](c4952-ovlfix2-meetclosed-least-injection-apart/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4953-ovlfix2-meetclosed-general-outside-apart`](c4953-ovlfix2-meetclosed-general-outside-apart/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4970-wholeinjbc-capn-unapart-ticket`](c4970-wholeinjbc-capn-unapart-ticket/end.toml) | `finals` | [`kk:t330-ovl-fun-ctor`](../texts/t330-ovl-fun-ctor/entry.toml) | 1 |
| [`c4971-wholeinjbc-square-out-of-probe-ticket`](c4971-wholeinjbc-square-out-of-probe-ticket/end.toml) | `nomodel` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c4975-wholeinjfu-capn-inf-unapart-ticket`](c4975-wholeinjfu-capn-inf-unapart-ticket/end.toml) | `finals` | [`kk:t330-ovl-fun-ctor`](../texts/t330-ovl-fun-ctor/entry.toml) | 1 |
| [`c4980-wholeinja-rhs-apart-covered-value`](c4980-wholeinja-rhs-apart-covered-value/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4981-wholeinja-rhs-apart-selfnoconf-ticket`](c4981-wholeinja-rhs-apart-selfnoconf-ticket/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4987-wholeinje2-rhs-noconf-injective-value`](c4987-wholeinje2-rhs-noconf-injective-value/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4990-wholeinjae-rhs-noconf-q-equated-nomodel`](c4990-wholeinjae-rhs-noconf-q-equated-nomodel/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4991-wholeinjae2-rhs-noconf-idem-nomodel`](c4991-wholeinjae2-rhs-noconf-idem-nomodel/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c4992-wholeinja2-rhs-apart-partner-junkfree-nomodel`](c4992-wholeinja2-rhs-apart-partner-junkfree-nomodel/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c5060-t841-one-way-two-injections`](c5060-t841-one-way-two-injections/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c5062-wtinj2-nojunk-second-injection-listed`](c5062-wtinj2-nojunk-second-injection-listed/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5080-soundprobe-onto-one-inj-apart`](c5080-soundprobe-onto-one-inj-apart/end.toml) | `nomodel` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5100-probe2-onto-two-inj-unused`](c5100-probe2-onto-two-inj-unused/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5101-probe2-onto-c-unvalued`](c5101-probe2-onto-c-unvalued/end.toml) | `nomodel` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5102-probe2-onto-c-functional`](c5102-probe2-onto-c-functional/end.toml) | `nomodel` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5103-probe2-onto-c-total`](c5103-probe2-onto-c-total/end.toml) | `nomodel` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5104-probe2-onto-c-function-total`](c5104-probe2-onto-c-function-total/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5110-port2-c-equals-inj-apart-nomodel`](c5110-port2-c-equals-inj-apart-nomodel/end.toml) | `nomodel` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5183-lawprobe4-written-unit-shape-inj-rewrite-lhs-nomodel`](c5183-lawprobe4-written-unit-shape-inj-rewrite-lhs-nomodel/end.toml) | `nomodel` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5185-lawfix1-written-unit-shape-idem-attr-rewrite-lhs-step`](c5185-lawfix1-written-unit-shape-idem-attr-rewrite-lhs-step/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5195-lawprobe5-overload-member-unit-law-rewrite-lhs-step`](c5195-lawprobe5-overload-member-unit-law-rewrite-lhs-step/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c5197-lawprobe5-t401-bare-variable-law-rewrite-lhs-nomodel`](c5197-lawprobe5-t401-bare-variable-law-rewrite-lhs-nomodel/end.toml) | `nomodel` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5220-coverage-nojunk-fn-empty-every-generator`](c5220-coverage-nojunk-fn-empty-every-generator/end.toml) | `open` | [`kk:t192-sort-no-constructor`](../texts/t192-sort-no-constructor/entry.toml) | 1 + default |
| [`c5290-fcticket-unread-apart-pigeonhole-nomodel`](c5290-fcticket-unread-apart-pigeonhole-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c5315-t842w-in-bound-not-forall-in-nomodel`](c5315-t842w-in-bound-not-forall-in-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c5316-t842w-bound-and-its-negation-nomodel`](c5316-t842w-bound-and-its-negation-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c5317-t842w-odd-cycle-apart-nomodel`](c5317-t842w-odd-cycle-apart-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c5318-t842w-membership-bound-exists-apart-nomodel`](c5318-t842w-membership-bound-exists-apart-nomodel/end.toml) | `nomodel` | [`kk:t842-carrier-bound-nomodel`](../texts/t842-carrier-bound-nomodel/entry.toml) | 1 |
| [`c5320-probec-cycle-several-inj-unstated-conditioned`](c5320-probec-cycle-several-inj-unstated-conditioned/end.toml) | `finals` | [`kk:t841-several-sort-injections`](../texts/t841-several-sort-injections/entry.toml) | 1 |
| [`c5361-cycinj-token-sort-one-ctor-conditioned`](c5361-cycinj-token-sort-one-ctor-conditioned/end.toml) | `finals` | [`kk:t710-ctor-terms-finite`](../texts/t710-ctor-terms-finite/entry.toml) | 1 |
| [`c5366-cycsib-sibling-sort-anywhere-ctor-t831`](c5366-cycsib-sibling-sort-anywhere-ctor-t831/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5430-cycsib2-target-k-sibling-ctor-conditioned`](c5430-cycsib2-target-k-sibling-ctor-conditioned/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5431-cycsib2-sibling-member-path-member-conditioned`](c5431-cycsib2-sibling-member-path-member-conditioned/end.toml) | `finals` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 |
| [`c5433-cycsib3-member-k-inj-target-conditioned`](c5433-cycsib3-member-k-inj-target-conditioned/end.toml) | `finals` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 |
| [`c5500-kdmemprobe-wtonto-member-args-omitted-apart-nomodel`](c5500-kdmemprobe-wtonto-member-args-omitted-apart-nomodel/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c5512-kdvarmem-unmarked-param-member-ctor-cycle-conditioned`](c5512-kdvarmem-unmarked-param-member-ctor-cycle-conditioned/end.toml) | `finals` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 |
| [`c5530-wtontomem-general-member-unlisted-onto-listed-nomodel`](c5530-wtontomem-general-member-unlisted-onto-listed-nomodel/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c5563-varprobe-inj-target-anywhere-var-ctor-conditioned`](c5563-varprobe-inj-target-anywhere-var-ctor-conditioned/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c5623-q31-wholeinje-injective-shared-value-nomodel`](c5623-q31-wholeinje-injective-shared-value-nomodel/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c5771-n1c-t710-unnamed-cycle-ground`](c5771-n1c-t710-unnamed-cycle-ground/end.toml) | `open` | [`kk:t710-ctor-terms-finite`](../texts/t710-ctor-terms-finite/entry.toml) | 1 + default |
| [`c5772-n1c-t711-unnamed-cycle-inj-ground`](c5772-n1c-t711-unnamed-cycle-inj-ground/end.toml) | `open` | [`kk:t710-ctor-terms-finite`](../texts/t710-ctor-terms-finite/entry.toml) | 1 + default |
| [`c5773-n1c-t197-overload-covered-match`](c5773-n1c-t197-overload-covered-match/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c5774-n1c-t407-least-member-vs-injection`](c5774-n1c-t407-least-member-vs-injection/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c5775-n1c-t330-ctor-over-function-injection`](c5775-n1c-t330-ctor-over-function-injection/end.toml) | `finals` | [`kk:t331-ovl-fun-lhs`](../texts/t331-ovl-fun-lhs/entry.toml) | 1 |
| [`c5777-n1c-t330-ctor-over-function-mark-oneway`](c5777-n1c-t330-ctor-over-function-mark-oneway/end.toml) | `finals` | [`kk:t331-ovl-fun-lhs`](../texts/t331-ovl-fun-lhs/entry.toml) | 1 |
| [`c5780-p3cut5-subsort-bound-decides`](c5780-p3cut5-subsort-bound-decides/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c5902-krules-t770-unclosed-function-value`](c5902-krules-t770-unclosed-function-value/end.toml) | `open` | [`kk:t770-io-result-error-sorts`](../texts/t770-io-result-error-sorts/entry.toml) | 1 + default |
| [`c5970-latent5b-nojunk-joint-cut-decides`](c5970-latent5b-nojunk-joint-cut-decides/end.toml) | `finals` | [`kk:t192-sort-no-constructor`](../texts/t192-sort-no-constructor/entry.toml) | 1 |
| [`c5990-injidem-diagonal-at-injection-steps`](c5990-injidem-diagonal-at-injection-steps/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c6285-k224c-supersort-collapse-over-make`](c6285-k224c-supersort-collapse-over-make/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c6308-survkill-readand-linv-and-top-left-inverse`](c6308-survkill-readand-linv-and-top-left-inverse/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c640-ovl-not-meet-closed`](c640-ovl-not-meet-closed/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c6450-n3zero2-inj-against-unnamed-exp`](c6450-n3zero2-inj-against-unnamed-exp/end.toml) | `open` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 + default |
| [`c6451-n3zero2-overload-form-other-symbol`](c6451-n3zero2-overload-form-other-symbol/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c6452-n3zero2-unit-factor`](c6452-n3zero2-unit-factor/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c6453-n3zero2-divides-beside-value`](c6453-n3zero2-divides-beside-value/end.toml) | `open` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 + default |
| [`c6943-mintcensus-t423-held-start-subsort-attribute`](c6943-mintcensus-t423-held-start-subsort-attribute/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c700-inj-closure-pair`](c700-inj-closure-pair/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c701-inj-inj-apart`](c701-inj-inj-apart/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c702-inj-inj-common-lower`](c702-inj-inj-common-lower/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c7131-keeps3-nojunk-extra-generator-not-coverage`](c7131-keeps3-nojunk-extra-generator-not-coverage/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c7140-keeps4-nojunk-third-subsort-injection-generator`](c7140-keeps4-nojunk-third-subsort-injection-generator/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c7141-keeps4-nojunk-nullary-base-q-relational`](c7141-keeps4-nojunk-nullary-base-q-relational/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c7142-keeps4-nojunk-parametric-nullary-instances`](c7142-keeps4-nojunk-parametric-nullary-instances/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c7143-keeps4-nojunk-result-sort-application-instance`](c7143-keeps4-nojunk-result-sort-application-instance/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c7144-keeps4-nojunk-domain-values-generators`](c7144-keeps4-nojunk-domain-values-generators/end.toml) | `finals` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 |
| [`c7145-keeps4-off-relation-inj-no-generator`](c7145-keeps4-off-relation-inj-no-generator/end.toml) | `open` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 + default |
| [`c7146-keeps4-t407-complete-nojunk-narrows-nongenerator`](c7146-keeps4-t407-complete-nojunk-narrows-nongenerator/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c781-nd-choice-inj-source-below`](c781-nd-choice-inj-source-below/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c7820-hooks5-empty-key`](c7820-hooks5-empty-key/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c7821-hooks5-empty-set-member`](c7821-hooks5-empty-set-member/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c7843-naming3-r7a02-ground-reverse-edge`](c7843-naming3-r7a02-ground-reverse-edge/end.toml) | `finals` | [`kk:t401-inj-ctor-distinct`](../texts/t401-inj-ctor-distinct/entry.toml) | 1 |
| [`c7860-keeps5-nojunk-rewrite-subsort-generator`](c7860-keeps5-nojunk-rewrite-subsort-generator/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c8002-ctlland-readand-sentence-equality-unread`](c8002-ctlland-readand-sentence-equality-unread/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c8009-ctlland-t197-as-written-taken`](c8009-ctlland-t197-as-written-taken/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c8032-ctlland-t399-closure-unread`](c8032-ctlland-t399-closure-unread/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c8034-ctlland-t401-overload-unread`](c8034-ctlland-t401-overload-unread/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c8035-ctlland-t407-as-written-taken`](c8035-ctlland-t407-as-written-taken/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c8036-ctlland-t407-overload-equal-covered-only-taken`](c8036-ctlland-t407-overload-equal-covered-only-taken/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c8043-ctlland-t831-inj-ctor-common-lower-unread`](c8043-ctlland-t831-inj-ctor-common-lower-unread/end.toml) | `finals` | [`kk:t399-inj-coherence-convention`](../texts/t399-inj-coherence-convention/entry.toml) | 1 |
| [`c8058-ctlland-k175-top-family-same-signature-unread`](c8058-ctlland-k175-top-family-same-signature-unread/end.toml) | `open` | [`kk:t407-overload-uncovered`](../texts/t407-overload-uncovered/entry.toml) | 1 + default |
| [`c8059-ctlland-linvprem-premise-counted`](c8059-ctlland-linvprem-premise-counted/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c8060-ctlland-ovlfix2-no-meet-unread`](c8060-ctlland-ovlfix2-no-meet-unread/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c8061-ctlland-ovlfix5b-clean-apart-counted`](c8061-ctlland-ovlfix5b-clean-apart-counted/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c9660-overload-axiom-commuted-least-members`](c9660-overload-axiom-commuted-least-members/end.toml) | `open` | [`kk:t197-overload-ctor`](../texts/t197-overload-ctor/entry.toml) | 1 + default |
| [`c9663-overload-axiom-both-orders-odd-terms-only`](c9663-overload-axiom-both-orders-odd-terms-only/end.toml) | `open` | [`kk:t332-ovl-fun-lhs-int`](../texts/t332-ovl-fun-lhs-int/entry.toml) | 1 + default |

</details>

## steps

_350 controls._

<details>
<summary>Show all 350 `steps` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c10303-forcedeq-common-heads-not-apart`](c10303-forcedeq-common-heads-not-apart/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c10306-cc-open-third-constant-inside`](c10306-cc-open-third-constant-inside/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c10706-owedfix-rewrite-left-bottom-applies-nowhere`](c10706-owedfix-rewrite-left-bottom-applies-nowhere/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c10830-t806-held-dv-key-step`](c10830-t806-held-dv-key-step/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c10832-t806-held-dv-key-consumed-step`](c10832-t806-held-dv-key-consumed-step/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c10834-t806-held-dv-bound-no-value`](c10834-t806-held-dv-bound-no-value/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c10857-conjread-other-conjunct-unread`](c10857-conjread-other-conjunct-unread/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c10872-lhs-function-constant-written-apart`](c10872-lhs-function-constant-written-apart/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c10874-lhs-function-equation-value-apart`](c10874-lhs-function-equation-value-apart/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c10877-lhs-function-constant-unrelated-split`](c10877-lhs-function-constant-unrelated-split/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c10879-lhs-function-constant-at-top-split`](c10879-lhs-function-constant-at-top-split/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c10891-cc-open-beside-nojunk-both`](c10891-cc-open-beside-nojunk-both/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c10892-cc-open-beside-nojunk-one`](c10892-cc-open-beside-nojunk-one/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c10944-t207-range-element-foreign-value-same`](c10944-t207-range-element-foreign-value-same/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c11103-equation-argument-function-value`](c11103-equation-argument-function-value/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c11106-zero-step-off-form-one-value-start`](c11106-zero-step-off-form-one-value-start/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c1120-world-t787-io-rest`](c1120-world-t787-io-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c11201-rat-add-foreign-nonlinear-meet`](c11201-rat-add-foreign-nonlinear-meet/end.toml) | `finals` | [`kk:t01-rule-applies`](../texts/t01-rule-applies/entry.toml) | 1 |
| [`c11203-map-key-foreign-rat-pair`](c11203-map-key-foreign-rat-pair/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1122-world-t788-ffi-rest`](c1122-world-t788-ffi-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1123-world-t789-unification-rest`](c1123-world-t789-unification-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1124-world-t775-kreflection-rest`](c1124-world-t775-kreflection-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1125-world-t781-timer-rest`](c1125-world-t781-timer-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1126-world-t468-rand-srand-uuid-rest`](c1126-world-t468-rand-srand-uuid-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c11465-left-image-written-order`](c11465-left-image-written-order/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c11755-cover-premise-variable-second`](c11755-cover-premise-variable-second/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c118-kdefaults-t202-unit-base`](c118-kdefaults-t202-unit-base/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c11817-ensures-term-second`](c11817-ensures-term-second/end.toml) | `finals` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 2 |
| [`c119-kdefaults-t208-no-value`](c119-kdefaults-t208-no-value/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12302-split-renamed-left-side-written-alike`](c12302-split-renamed-left-side-written-alike/end.toml) | `finals` | [`kk:t423-unstated-fact-conditional-end`](../texts/t423-unstated-fact-conditional-end/entry.toml) | 1 |
| [`c12305-step-function-variable-witness`](c12305-step-function-variable-witness/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c12306-step-function-variable-unstated-meet`](c12306-step-function-variable-unstated-meet/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c124-kdefaults-t396-ctor-facts`](c124-kdefaults-t396-ctor-facts/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 2 |
| [`c12406-attr-form-rule-marks-twin`](c12406-attr-form-rule-marks-twin/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c12407-attr-form-owise-payload`](c12407-attr-form-owise-payload/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c12409-attr-form-equation-owise-payload`](c12409-attr-form-equation-owise-payload/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c12414-attr-form-world-result-sort-dv-payload`](c12414-attr-form-world-result-sort-dv-payload/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12415-attr-form-world-result-sort-dv-sort-parameter`](c12415-attr-form-world-result-sort-dv-sort-parameter/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12431-attr-unread-world-result-sort-label`](c12431-attr-unread-world-result-sort-label/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12432-attr-unread-world-result-sort-unknown-head`](c12432-attr-unread-world-result-sort-unknown-head/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12433-attr-unread-world-result-sort-constructor`](c12433-attr-unread-world-result-sort-constructor/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12434-attr-form-world-result-sort-hook-payload`](c12434-attr-form-world-result-sort-hook-payload/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12508-list-getmint-plain-two-suffix`](c12508-list-getmint-plain-two-suffix/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12509-list-updatemint-plain-two-suffix`](c12509-list-updatemint-plain-two-suffix/end.toml) | `unsupported` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c1258-kdt397inj-t397-functional-inj-off-relation`](c1258-kdt397inj-t397-functional-inj-off-relation/end.toml) | `open` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 + default |
| [`c1259-kdt397inst-t397-functional-instance`](c1259-kdt397inst-t397-functional-instance/end.toml) | `open` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 + default |
| [`c1264-kdt397inj-t397-functional-inj-several`](c1264-kdt397inj-t397-functional-inj-several/end.toml) | `open` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 + default |
| [`c1265-str2tok-t529-off-literal-unstated`](c1265-str2tok-t529-off-literal-unstated/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12719-plain-meet-rhs-or-bottom`](c12719-plain-meet-rhs-or-bottom/end.toml) | `finals/open` | [`kk:t05-rule-ensures-result`](../texts/t05-rule-ensures-result/entry.toml) | 2 + default |
| [`c12725-owise-on-union-copy-left`](c12725-owise-on-union-copy-left/end.toml) | `unsupported` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c12726-plain-meet-literal-result`](c12726-plain-meet-literal-result/end.toml) | `finals/open` | [`kk:t05-rule-ensures-result`](../texts/t05-rule-ensures-result/entry.toml) | 2 + default |
| [`c12806-hook-form-ctor-twin`](c12806-hook-form-ctor-twin/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c12827-hook-keyword-fn-in-lhs-twin`](c12827-hook-keyword-fn-in-lhs-twin/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c12885-priority-on-t02-unit-form`](c12885-priority-on-t02-unit-form/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c12960-t30-marked-key-under-bool-not`](c12960-t30-marked-key-under-bool-not/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c12961-apply-marked-key-equation-argument`](c12961-apply-marked-key-equation-argument/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c13-t13-uncovered`](c13-t13-uncovered/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1300-world-t787-io-hookless-results`](c1300-world-t787-io-hookless-results/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1301-world-t788-ffi-call-ffitype`](c1301-world-t788-ffi-call-ffitype/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c132-kd400-t493-injective-unselected`](c132-kd400-t493-injective-unselected/end.toml) | `open` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 + default |
| [`c133-kd400-prio-pair`](c133-kd400-prio-pair/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c1345-t836c-t397-functional-replaceat-negative-start`](c1345-t836c-t397-functional-replaceat-negative-start/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1346-t836c-t397-functional-get-past-end`](c1346-t836c-t397-functional-get-past-end/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1430-world-t788-ffi-bytes-rest`](c1430-world-t788-ffi-bytes-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1492-kdsubst-t476-uncovered`](c1492-kdsubst-t476-uncovered/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1531-jsonk-t795-converted`](c1531-jsonk-t795-converted/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1532-jsonk-object-value-ticket`](c1532-jsonk-object-value-ticket/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1564-float-root-exact-inexact`](c1564-float-root-exact-inexact/end.toml) | `finals/open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 2 + default |
| [`c1566-float-rem-zero-divisor`](c1566-float-rem-zero-divisor/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1756-kdfollowa-t142-int2float-down`](c1756-kdfollowa-t142-int2float-down/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1767-kdfollowb-t143-zero-divisor-picks`](c1767-kdfollowb-t143-zero-divisor-picks/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1800-kdt803-json-subsort-null`](c1800-kdt803-json-subsort-null/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c182-t13-residual-in-successor`](c182-t13-residual-in-successor/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c186-t409-rule-orders-agree`](c186-t409-rule-orders-agree/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c1880-kdjsoninj-injected-converted`](c1880-kdjsoninj-injected-converted/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c19-two-open-points`](c19-two-open-points/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c1935-two-tickets-unsplit`](c1935-two-tickets-unsplit/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c1990-cutvar-var-cut-steps`](c1990-cutvar-var-cut-steps/end.toml) | `finals` | [`kk:t01-rule-applies`](../texts/t01-rule-applies/entry.toml) | 1 |
| [`c203-strslice-t175-replace-no-value`](c203-strslice-t175-replace-no-value/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c207-strslice-t176-count-empty`](c207-strslice-t176-count-empty/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c2080-dropres-residual-dropped`](c2080-dropres-residual-dropped/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c2105-kdt741print-dropped`](c2105-kdt741print-dropped/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c2106-kdt741print-instance`](c2106-kdt741print-instance/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c2176-condalpha-two-bound`](c2176-condalpha-two-bound/end.toml) | `finals` | [`kk:t01-rule-applies`](../texts/t01-rule-applies/entry.toml) | 1 |
| [`c2200-fnargs-string-total`](c2200-fnargs-string-total/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c2201-fnread-string-bottom`](c2201-fnread-string-bottom/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c2308-libhook-t405-foreign-rest`](c2308-libhook-t405-foreign-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c24-self-equation`](c24-self-equation/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c249-collslice-list-step`](c249-collslice-list-step/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c27-and-silent-first`](c27-and-silent-first/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c28-and-total-first`](c28-and-total-first/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c304-bytesslice-t179-memset-bounds`](c304-bytesslice-t179-memset-bounds/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c305-bytesslice-t447-replaceat-negative-start`](c305-bytesslice-t447-replaceat-negative-start/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c306-bytesslice-t450-memset-value`](c306-bytesslice-t450-memset-value/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c325-floatslice-t442-nonpositive-field`](c325-floatslice-t442-nonpositive-field/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c327-floatslice-t142-int2float-inexact`](c327-floatslice-t142-int2float-inexact/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c342-mintslice-t441-rem-zero`](c342-mintslice-t441-rem-zero/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c343-mintslice-t441-div-zero`](c343-mintslice-t441-div-zero/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3579-ffifree-t207-free-below-kitem-unit`](c3579-ffifree-t207-free-below-kitem-unit/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3580-ffifree-t207-free-not-kitem-none`](c3580-ffifree-t207-free-not-kitem-none/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3582-ffifree-t405-free-arity-rest`](c3582-ffifree-t405-free-arity-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3652-param5-t468-no-width-rest`](c3652-param5-t468-no-width-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3682-floatnan2-exponent-nan-not-total`](c3682-floatnan2-exponent-nan-not-total/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3684-floatnan2-atan2-nan-rest`](c3684-floatnan2-atan2-nan-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3934-floatnan3-rem-nan-operand`](c3934-floatnan3-rem-nan-operand/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3936-floatnan3-exp-nan-not-total`](c3936-floatnan3-exp-nan-not-total/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c3984-condnfgaps-ctor-nojunk-at-s`](c3984-condnfgaps-ctor-nojunk-at-s/end.toml) | `finals` | [`kk:t423-unstated-fact-conditional-end`](../texts/t423-unstated-fact-conditional-end/entry.toml) | 1 |
| [`c3985-condnfgaps-ctor-plain-splits`](c3985-condnfgaps-ctor-plain-splits/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4000-hook-t524-log-string-rest`](c4000-hook-t524-log-string-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4043-kdside6-t05-ensures-blocks`](c4043-kdside6-t05-ensures-blocks/end.toml) | `finals` | [`kk:t05-rule-ensures-result`](../texts/t05-rule-ensures-result/entry.toml) | 2 |
| [`c4050-audit2-t214-owise-unvalued`](c4050-audit2-t214-owise-unvalued/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4051-audit2-t214-owise-both-read`](c4051-audit2-t214-owise-both-read/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4056-audit5-eq-right-head-unvalued`](c4056-audit5-eq-right-head-unvalued/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4057-audit6-eq-right-head-bare-unvalued`](c4057-audit6-eq-right-head-bare-unvalued/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4081-param7-t468-list-getmint-no-width`](c4081-param7-t468-list-getmint-no-width/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4082-param7-t468-bytes-getmint-no-width`](c4082-param7-t468-bytes-getmint-no-width/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4200-audit9-t178-replaceat-end-stands`](c4200-audit9-t178-replaceat-end-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4201-audit9-t179-memset-stands`](c4201-audit9-t179-memset-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4202-audit9-t448-replaceat-empty-stands`](c4202-audit9-t448-replaceat-empty-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4250-h2none3-t532-atan2-origin-rest`](c4250-h2none3-t532-atan2-origin-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4265-floatround-log-two`](c4265-floatround-log-two/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4300-audit10-t447-replaceat-negative-stands`](c4300-audit10-t447-replaceat-negative-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4301-audit10-t447-memset-negative-stands`](c4301-audit10-t447-memset-negative-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4302-audit10-t450-memset-value-stands`](c4302-audit10-t450-memset-value-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4303-audit11-t460-memset-negative-count-stands`](c4303-audit11-t460-memset-negative-count-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4304-audit11-t478-memset-empty-value-stands`](c4304-audit11-t478-memset-empty-value-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4305-audit11-t459-memset-empty-end-stands`](c4305-audit11-t459-memset-empty-end-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4306-audit11-t459-memset-empty-off-stands`](c4306-audit11-t459-memset-empty-off-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4307-audit11-t181-pad-stands`](c4307-audit11-t181-pad-stands/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4341-ctorprem-unstated-premise-conditioned`](c4341-ctorprem-unstated-premise-conditioned/end.toml) | `finals` | [`kk:t423-unstated-fact-conditional-end`](../texts/t423-unstated-fact-conditional-end/entry.toml) | 1 |
| [`c4475-unstg6-param-head-splits`](c4475-unstg6-param-head-splits/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4476-unstg6-map-two-asks`](c4476-unstg6-map-two-asks/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4521-floatsup4-t809-rem-zero-by-zero`](c4521-floatsup4-t809-rem-zero-by-zero/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4522-floatsup4-t809-rem-infinite-dividend`](c4522-floatsup4-t809-rem-infinite-dividend/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4523-floatsup4-t809-rem-infinite-divisor`](c4523-floatsup4-t809-rem-infinite-divisor/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4530-injguard-ctor-eqs-injective-consistent`](c4530-injguard-ctor-eqs-injective-consistent/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4541-wholeinj-ctor-eqs-injective-unapplied-consistent`](c4541-wholeinj-ctor-eqs-injective-unapplied-consistent/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4542-wholeinj-ctor-eqs-injective-unapplied-undecided`](c4542-wholeinj-ctor-eqs-injective-unapplied-undecided/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4544-wholeinj-ctor-eqs-injective-unvalued-undecided`](c4544-wholeinj-ctor-eqs-injective-unvalued-undecided/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4562-gateread2-t413-inj-no-basis`](c4562-gateread2-t413-inj-no-basis/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4563-gateread2-t421-next-implied-priority`](c4563-gateread2-t421-next-implied-priority/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4565-gateread2-t421-next-no-rule-nomodel`](c4565-gateread2-t421-next-no-rule-nomodel/end.toml) | `nomodel` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4571-multisort-json-cycle-value`](c4571-multisort-json-cycle-value/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4643-floatsup5-t809-two-infinities`](c4643-floatsup5-t809-two-infinities/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4691-nextkill-t836-next-into-empty-no-rule`](c4691-nextkill-t836-next-into-empty-no-rule/end.toml) | `nomodel` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c4750-floatsup7-exp-infinity-not-total`](c4750-floatsup7-exp-infinity-not-total/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4752-floatsup7-log-negative-rest`](c4752-floatsup7-log-negative-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4753-floatsup7-tan-one`](c4753-floatsup7-tan-one/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4754-floatsup7-asin-one`](c4754-floatsup7-asin-one/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c4755-floatsup7-acos-minus-one`](c4755-floatsup7-acos-minus-one/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5-t424-6-outside`](c5-t424-6-outside/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c505-floatslice-t140-inexact-sum`](c505-floatslice-t140-inexact-sum/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5061-t841-triangle-value-two-injections`](c5061-t841-triangle-value-two-injections/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c507-floatslice-t143-zero-divisor`](c507-floatslice-t143-zero-divisor/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5130-floatinf-add-infinity-withheld`](c5130-floatinf-add-infinity-withheld/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5131-floatinf-sub-infinity-withheld`](c5131-floatinf-sub-infinity-withheld/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5132-floatinf-mul-infinity-withheld`](c5132-floatinf-mul-infinity-withheld/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5133-floatinf-div-infinity-withheld`](c5133-floatinf-div-infinity-withheld/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5134-floatinf-add-infinity-two-formats-withheld`](c5134-floatinf-add-infinity-two-formats-withheld/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c52-h2-int-pow-negative`](c52-h2-int-pow-negative/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5221-coverage-plain-generators-fn-junk-residual`](c5221-coverage-plain-generators-fn-junk-residual/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5222-coverage-ctor-attr-nojunk-fn-empty`](c5222-coverage-ctor-attr-nojunk-fn-empty/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5306-pairprobe-member-self-nonlinear-rule`](c5306-pairprobe-member-self-nonlinear-rule/end.toml) | `open` | [`kk:t17-nonlinear`](../texts/t17-nonlinear/entry.toml) | 1 + default |
| [`c5307-pairprobe-member-self-requires-equals`](c5307-pairprobe-member-self-requires-equals/end.toml) | `open` | [`kk:t01-rule-applies`](../texts/t01-rule-applies/entry.toml) | 1 + default |
| [`c5342-kdc1345-t836c-t397-decided-replaceat-unnamed-unread`](c5342-kdc1345-t836c-t397-decided-replaceat-unnamed-unread/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c540-bytes3-t460-memset-negative-count`](c540-bytes3-t460-memset-negative-count/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c541-bytes3-t478-memset-empty-value`](c541-bytes3-t478-memset-empty-value/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5520-kdinjstep-noninjective-lhs-step`](c5520-kdinjstep-noninjective-lhs-step/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5622-bindrefine-req-holds-not-one-way`](c5622-bindrefine-req-holds-not-one-way/end.toml) | `finals` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 |
| [`c5643-n2gap-krypto-foreign-rest`](c5643-n2gap-krypto-foreign-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5648-floatinf2-negative-limits`](c5648-floatinf2-negative-limits/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5649-floatinf2-sub-two-infinities-indeterminate`](c5649-floatinf2-sub-two-infinities-indeterminate/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5650-floatinf3-sum-quotient-negative-limits`](c5650-floatinf3-sum-quotient-negative-limits/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5651-floatinf3-indeterminate-sum-quotient`](c5651-floatinf3-indeterminate-sum-quotient/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5652-floatinf3-zero-times-infinity`](c5652-floatinf3-zero-times-infinity/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5653-floatinf3-infinite-divisor`](c5653-floatinf3-infinite-divisor/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5654-floatspell-operand-token-spellings`](c5654-floatspell-operand-token-spellings/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5655-floatinf3-unnamed-results-consumed`](c5655-floatinf3-unnamed-results-consumed/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5656-floatinf3-zero-dividend-infinite-divisor`](c5656-floatinf3-zero-dividend-infinite-divisor/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5660-n1b-root-infinite-operand`](c5660-n1b-root-infinite-operand/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5661-n1b-infinite-dividend-zero-divisor`](c5661-n1b-infinite-dividend-zero-divisor/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5662-n1b-max-min-infinite-operand`](c5662-n1b-max-min-infinite-operand/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5663-n1b-round-infinite-operand`](c5663-n1b-round-infinite-operand/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5664-n1b-round-nan-unhosted`](c5664-n1b-round-nan-unhosted/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5665-n1b-infinite-dividend-two-formats`](c5665-n1b-infinite-dividend-two-formats/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5667-n1b-declaration-silences-consumed`](c5667-n1b-declaration-silences-consumed/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5668-n1b-special-operand-rows-consumed`](c5668-n1b-special-operand-rows-consumed/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5713-n1c-t837-add-nan-inside`](c5713-n1c-t837-add-nan-inside/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5785-p3cut5-t330-written-apart-decides`](c5785-p3cut5-t330-written-apart-decides/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c5803-n1wit-t427-out-of-range-literal`](c5803-n1wit-t427-out-of-range-literal/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c5905-krules2-t207-world-off-sort-none`](c5905-krules2-t207-world-off-sort-none/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6206-kdjsonk-t795-thin-infinity`](c6206-kdjsonk-t795-thin-infinity/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6208-kdjsonk-t795-entry-value-entry`](c6208-kdjsonk-t795-entry-value-entry/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6209-kdjsonk-t834-object-array-item`](c6209-kdjsonk-t834-object-array-item/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6210-kdjsonk-t475-ctor-text-subsort`](c6210-kdjsonk-t475-ctor-text-subsort/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6211-kdjsonk-t803-subsort-below-foo`](c6211-kdjsonk-t803-subsort-below-foo/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6309-survkill-t454-getmint-two-suffix-instance`](c6309-survkill-t454-getmint-two-suffix-instance/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6316-survkill-t30-make-resid-held`](c6316-survkill-t30-make-resid-held/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6317-survkill-t30-size-of-make-resid`](c6317-survkill-t30-size-of-make-resid/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6401-residfix-branch-tie-dropped`](c6401-residfix-branch-tie-dropped/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6403-residfix-ctor-premises-exclusive`](c6403-residfix-ctor-premises-exclusive/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6501-c11land-t13-unlinked-two-keys-residual`](c6501-c11land-t13-unlinked-two-keys-residual/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c66-c1-map-key-undecided`](c66-c1-map-key-undecided/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6700-corpusctl-drop-two-successors`](c6700-corpusctl-drop-two-successors/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6701-corpusctl-drop-kept-then-dropped`](c6701-corpusctl-drop-kept-then-dropped/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c680-sortvar-rule-instance`](c680-sortvar-rule-instance/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c681-sortvar-rule-no-instance`](c681-sortvar-rule-no-instance/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c6904-eqprio-cc-priority-withdrawn`](c6904-eqprio-cc-priority-withdrawn/end.toml) | `finals` | [`kk:t423-unstated-fact-conditional-end`](../texts/t423-unstated-fact-conditional-end/entry.toml) | 1 |
| [`c6940-mintcensus-t454-getmint-mint-sort-argument`](c6940-mintcensus-t454-getmint-mint-sort-argument/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6941-mintcensus-t454-start-literal-unused-alias-argument`](c6941-mintcensus-t454-start-literal-unused-alias-argument/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6945-mintcensus3-t454-axiom-literal-unused-alias-argument`](c6945-mintcensus3-t454-axiom-literal-unused-alias-argument/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6946-mintcensus3-t454-getmint-compound-width`](c6946-mintcensus3-t454-getmint-compound-width/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6947-mintcensus3-t454-getmint-declared-width`](c6947-mintcensus3-t454-getmint-declared-width/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6948-mintcensus3-t454-alias-right-side-literal`](c6948-mintcensus3-t454-alias-right-side-literal/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6949-mintcensus3-t454-claim-literal`](c6949-mintcensus3-t454-claim-literal/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6960-defdrop-subst-unoccurring-residual`](c6960-defdrop-subst-unoccurring-residual/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6961-defdrop-ite-held-dv-not-taken`](c6961-defdrop-ite-held-dv-not-taken/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6962-defdrop-map-choice-held-dv-value`](c6962-defdrop-map-choice-held-dv-value/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6963-defdrop2-subst-marked-nested`](c6963-defdrop2-subst-marked-nested/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c6964-defdrop2-ite-dv-reprint-one-ceil`](c6964-defdrop2-ite-dv-reprint-one-ceil/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c704-rhs-bottom-inside`](c704-rhs-bottom-inside/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c708-req-false-next`](c708-req-false-next/end.toml) | `finals` | [`kk:t01-rule-applies`](../texts/t01-rule-applies/entry.toml) | 1 |
| [`c709-req-undefined-next`](c709-req-undefined-next/end.toml) | `finals` | [`kk:t01-rule-applies`](../texts/t01-rule-applies/entry.toml) | 1 |
| [`c710-req-larger-not-judged`](c710-req-larger-not-judged/end.toml) | `finals` | [`kk:t01-rule-applies`](../texts/t01-rule-applies/entry.toml) | 1 |
| [`c711-req-larger-undecided-unjudged`](c711-req-larger-undecided-unjudged/end.toml) | `finals` | [`kk:t01-rule-applies`](../texts/t01-rule-applies/entry.toml) | 1 |
| [`c7302-readord-nojunk-flat`](c7302-readord-nojunk-flat/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c7303-readord-nojunk-nested`](c7303-readord-nojunk-nested/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c7304-readord-nojunk-ctor-flat`](c7304-readord-nojunk-ctor-flat/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c7305-readord-nojunk-ctor-nested`](c7305-readord-nojunk-ctor-nested/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c7310-readord-and-top-nottop`](c7310-readord-and-top-nottop/end.toml) | `finals` | [`kk:t07-undefined-initial-term`](../texts/t07-undefined-initial-term/entry.toml) | 1 |
| [`c7311-readord-and-nottop-top`](c7311-readord-and-nottop-top/end.toml) | `finals` | [`kk:t07-undefined-initial-term`](../texts/t07-undefined-initial-term/entry.toml) | 1 |
| [`c7312-readord-and-three-flat`](c7312-readord-and-three-flat/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c7313-readord-and-three-nested`](c7313-readord-and-three-nested/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c741-resid-dropped-by-step`](c741-resid-dropped-by-step/end.toml) | `finals/open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 4 + default |
| [`c742-resid-kept-by-step`](c742-resid-kept-by-step/end.toml) | `finals/open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 4 + default |
| [`c750-kdbytes5-t538-mint-unsigned`](c750-kdbytes5-t538-mint-unsigned/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c751-kdbytes5-t541-decode-ill-formed`](c751-kdbytes5-t541-decode-ill-formed/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c752-kdbytes5-t542-decode-partial`](c752-kdbytes5-t542-decode-partial/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c753-kdbytes5-codec-values`](c753-kdbytes5-codec-values/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c754-kdbytes6-t541-utf8-ill-formed`](c754-kdbytes6-t541-utf8-ill-formed/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c755-kdbytes6-t539-utf8-rows-utf16-pair`](c755-kdbytes6-t539-utf8-rows-utf16-pair/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c756-kdbytes6-t541-utf16-unpaired`](c756-kdbytes6-t541-utf16-unpaired/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c757-kdbytes6-t539-utf8-non-shortest`](c757-kdbytes6-t539-utf8-non-shortest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c758-kdbytes6-t539-utf8-surrogate`](c758-kdbytes6-t539-utf8-surrogate/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c77-dd-t03-unmet-applied`](c77-dd-t03-unmet-applied/end.toml) | `finals` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 3 |
| [`c7752-naming-r4name08-kywd-enum-first`](c7752-naming-r4name08-kywd-enum-first/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c7753-naming-r4name08-kywd-other-first`](c7753-naming-r4name08-kywd-other-first/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c7840-naming3-r7a01-rule-param-escapes`](c7840-naming3-r7a01-rule-param-escapes/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c7844-naming3-r7a03-schema-unit-places`](c7844-naming3-r7a03-schema-unit-places/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c7845-naming3-r7a03-ground-unit-places`](c7845-naming3-r7a03-ground-unit-places/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c7846-naming3-r7a06-sibling-binders-same`](c7846-naming3-r7a06-sibling-binders-same/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c7847-naming3-r7a06-sibling-binders-renamed`](c7847-naming3-r7a06-sibling-binders-renamed/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c79-dd-t03-inadmissible`](c79-dd-t03-inadmissible/end.toml) | `open/unsupported` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 2 + default |
| [`c790-resid-dropped-by-list-size`](c790-resid-dropped-by-list-size/end.toml) | `finals/open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 2 + default |
| [`c792-resid-dropped-by-map-lookup`](c792-resid-dropped-by-map-lookup/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c793-resid-dropped-by-map-choice`](c793-resid-dropped-by-map-choice/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c7939-endkind5-empty-list-other-sort`](c7939-endkind5-empty-list-other-sort/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c794-resid-dropped-by-ite`](c794-resid-dropped-by-ite/end.toml) | `finals/open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 2 + default |
| [`c800-minthooks-getmint-host`](c800-minthooks-getmint-host/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c801-minthooks-updatemint-host`](c801-minthooks-updatemint-host/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8014-ctlland-t441-rest-taken`](c8014-ctlland-t441-rest-taken/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8015-ctlland-t441-some-value-taken`](c8015-ctlland-t441-some-value-taken/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c802-minthooks-substrmint-host`](c802-minthooks-substrmint-host/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c803-minthooks-replaceatmint-host`](c803-minthooks-replaceatmint-host/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8040-ctlland-t522-far-degree-rounded-one`](c8040-ctlland-t522-far-degree-rounded-one/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c806-minthooks-t538-substrmint-top-bit`](c806-minthooks-t538-substrmint-top-bit/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c820-kddefcite-t712-chrchar-surrogate`](c820-kddefcite-t712-chrchar-surrogate/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c821-kddefcite-t448-replaceat-empty-below`](c821-kddefcite-t448-replaceat-empty-below/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c822-kddefcite-t448-replaceat-empty-past`](c822-kddefcite-t448-replaceat-empty-past/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8232-r9t423-no-edges-one`](c8232-r9t423-no-edges-one/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8233-r9t423-no-edges-leading-zero`](c8233-r9t423-no-edges-leading-zero/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8243-r9inj-diagonal-second`](c8243-r9inj-diagonal-second/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 + default |
| [`c8244-r9inj-diagonal-first`](c8244-r9inj-diagonal-first/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 + default |
| [`c84-kplain-one-value-unstated`](c84-kplain-one-value-unstated/end.toml) | `open` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 + default |
| [`c85-kplain-apart-unstated`](c85-kplain-apart-unstated/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c8513-burneq-make-priority`](c8513-burneq-make-priority/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c86-kplain-one-way-unstated`](c86-kplain-one-way-unstated/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c8710-r10eq-priority-cover`](c8710-r10eq-priority-cover/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8942-burnmisc-link-claim`](c8942-burnmisc-link-claim/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8995-r11fix-cover-mint-a`](c8995-r11fix-cover-mint-a/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c8996-r11fix-cover-mint-b`](c8996-r11fix-cover-mint-b/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9208-r13sound-growing-condition`](c9208-r13sound-growing-condition/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9209-r13sound-finite-condition`](c9209-r13sound-finite-condition/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9300-r13det-held`](c9300-r13det-held/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9301-r13det-held-reprint`](c9301-r13det-held-reprint/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9310-r13det-divide`](c9310-r13det-divide/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9311-r13det-held-start`](c9311-r13det-held-start/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9316-r13det-divide-fixed`](c9316-r13det-divide-fixed/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c94-alias-capture-read`](c94-alias-capture-read/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9400-thin-literal-start`](c9400-thin-literal-start/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9401-thin-literal-start-respelled`](c9401-thin-literal-start-respelled/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9406-mint-literal-guard`](c9406-mint-literal-guard/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9407-mint-literal-guard-respelled`](c9407-mint-literal-guard-respelled/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9408-mint-literal-two-guards`](c9408-mint-literal-two-guards/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9409-mint-literal-two-guards-respelled`](c9409-mint-literal-two-guards-respelled/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9416-float-literal-guard`](c9416-float-literal-guard/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9417-float-literal-guard-respelled`](c9417-float-literal-guard-respelled/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9418-thin-literal-negative-zero`](c9418-thin-literal-negative-zero/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9424-thin-nan-guard`](c9424-thin-nan-guard/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9425-thin-nan-guard-letter-case`](c9425-thin-nan-guard-letter-case/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9426-thin-infinity-start`](c9426-thin-infinity-start/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9427-thin-infinity-start-respelled`](c9427-thin-infinity-start-respelled/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9428-uncomputed-format-literals`](c9428-uncomputed-format-literals/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9429-thin-literal-data-p1x8`](c9429-thin-literal-data-p1x8/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9430-thin-literal-data-p1x2`](c9430-thin-literal-data-p1x2/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9431-int-literal-long`](c9431-int-literal-long/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9434-uncomputed-literals-held`](c9434-uncomputed-literals-held/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9456-duplicate-equations-twice`](c9456-duplicate-equations-twice/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 + default |
| [`c9459-growing-rule-doubling`](c9459-growing-rule-doubling/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9461-growing-rule-inert-rules`](c9461-growing-rule-inert-rules/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9462-growing-equation-doubling`](c9462-growing-equation-doubling/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c9463-growing-equation-branching`](c9463-growing-equation-branching/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c9464-growing-condition-inert-rules`](c9464-growing-condition-inert-rules/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9465-growing-equality-many-equations`](c9465-growing-equality-many-equations/end.toml) | `finals` | [`kk:t06-final-configuration`](../texts/t06-final-configuration/entry.toml) | 1 |
| [`c9478-search-level-split-successor-first`](c9478-search-level-split-successor-first/end.toml) | `finals/open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 2 + default |
| [`c9479-search-level-split-successor-last`](c9479-search-level-split-successor-last/end.toml) | `finals/open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 2 + default |
| [`c9480-rewrite-result-ensures-first`](c9480-rewrite-result-ensures-first/end.toml) | `finals` | [`kk:t05-rule-ensures-result`](../texts/t05-rule-ensures-result/entry.toml) | 1 |
| [`c9481-rewrite-result-ensures-last`](c9481-rewrite-result-ensures-last/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9482-rewrite-result-false-ensures-first`](c9482-rewrite-result-false-ensures-first/end.toml) | `finals` | [`kk:t05-rule-ensures-result`](../texts/t05-rule-ensures-result/entry.toml) | 1 |
| [`c9483-rewrite-result-false-ensures-last`](c9483-rewrite-result-false-ensures-last/end.toml) | `finals` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 |
| [`c9500-deep-written-start`](c9500-deep-written-start/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9551-rule-as-account-key-absent`](c9551-rule-as-account-key-absent/end.toml) | `finals` | [`kk:t17-nonlinear`](../texts/t17-nonlinear/entry.toml) | 1 |
| [`c9552-equation-as-argument-binds-whole`](c9552-equation-as-argument-binds-whole/end.toml) | `finals` | [`kk:t18-as-pattern`](../texts/t18-as-pattern/entry.toml) | 1 |
| [`c9555-rule-cell-map-two-entries-same-key`](c9555-rule-cell-map-two-entries-same-key/end.toml) | `finals` | [`kk:t17-nonlinear`](../texts/t17-nonlinear/entry.toml) | 1 |
| [`c9564-rule-right-side-andthen-undefined-operand`](c9564-rule-right-side-andthen-undefined-operand/end.toml) | `finals` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 |
| [`c9565-start-andthen-undefined-under-constructor`](c9565-start-andthen-undefined-under-constructor/end.toml) | `finals` | [`kk:t07-undefined-initial-term`](../texts/t07-undefined-initial-term/entry.toml) | 1 |
| [`c9566-start-orelse-undefined-under-constructor`](c9566-start-orelse-undefined-under-constructor/end.toml) | `finals` | [`kk:t07-undefined-initial-term`](../texts/t07-undefined-initial-term/entry.toml) | 1 |
| [`c9567-start-bare-andthen-undefined-operand`](c9567-start-bare-andthen-undefined-operand/end.toml) | `finals` | [`kk:t07-undefined-initial-term`](../texts/t07-undefined-initial-term/entry.toml) | 1 |
| [`c9571-library-ediv-lemma-premise-flipped`](c9571-library-ediv-lemma-premise-flipped/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9574-rule-right-side-andthen-undefined-first-operand`](c9574-rule-right-side-andthen-undefined-first-operand/end.toml) | `finals` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 |
| [`c9723-getmint-byte-top-bit-unsigned`](c9723-getmint-byte-top-bit-unsigned/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c9813-representative-ground-mirrored`](c9813-representative-ground-mirrored/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9814-representative-ground-written`](c9814-representative-ground-written/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9823-representative-constructor-over-smaller`](c9823-representative-constructor-over-smaller/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9824-representative-ground-over-pattern`](c9824-representative-ground-over-pattern/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9825-representative-tie-as-written`](c9825-representative-tie-as-written/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9846-representative-cover-pattern-pair`](c9846-representative-cover-pattern-pair/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9847-representative-injected-constructor`](c9847-representative-injected-constructor/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9848-representative-cover-pattern-pair-commuted`](c9848-representative-cover-pattern-pair-commuted/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9849-representative-mutual-cover-smaller`](c9849-representative-mutual-cover-smaller/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9850-representative-mutual-cover-smaller-commuted`](c9850-representative-mutual-cover-smaller-commuted/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9851-representative-mutual-cover-tie`](c9851-representative-mutual-cover-tie/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9852-representative-neither-cover`](c9852-representative-neither-cover/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9853-representative-mutual-cover-constructor`](c9853-representative-mutual-cover-constructor/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c9854-representative-injection-side-read`](c9854-representative-injection-side-read/end.toml) | `finals` | [`kk:t02-step-successors`](../texts/t02-step-successors/entry.toml) | 1 |
| [`c990-kdundesc-t792-sort-rest`](c990-kdundesc-t792-sort-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c991-kdundesc-t793-category-rest`](c991-kdundesc-t793-category-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c993-kdundesc-t468-sext-rest`](c993-kdundesc-t468-sext-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c994-kdundesc-described-unread-ticket`](c994-kdundesc-described-unread-ticket/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |
| [`c995-kdworld-t468-time-rest`](c995-kdworld-t468-time-rest/end.toml) | `open` | [`kk:t03-applied-rule-blocks`](../texts/t03-applied-rule-blocks/entry.toml) | 1 + default |

</details>

## strings

_69 controls._

<details>
<summary>Show all 69 `strings` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c1061-attr-stringbuffer-impure`](c1061-attr-stringbuffer-impure/end.toml) | `finals` | [`kk:t474-stringbuffer-modules`](../texts/t474-stringbuffer-modules/entry.toml) | 1 |
| [`c1260-kdmutbsi-t793-category-defined`](c1260-kdmutbsi-t793-category-defined/end.toml) | `open` | [`kk:t793-string-category-results`](../texts/t793-string-category-results/entry.toml) | 1 + default |
| [`c12939-bytes-foreign-order-function-constant`](c12939-bytes-foreign-order-function-constant/end.toml) | `unsupported` | [`kk:t495-bytes-foreign-enum-value`](../texts/t495-bytes-foreign-enum-value/entry.toml) | 1 |
| [`c12942-bytes-carrier-two-thousand-escaped-bytes`](c12942-bytes-carrier-two-thousand-escaped-bytes/end.toml) | `finals` | [`kk:t181-pad-at-least`](../texts/t181-pad-at-least/entry.toml) | 1 |
| [`c1308-strslice-t712-chrchar-surrogate-no-value`](c1308-strslice-t712-chrchar-surrogate-no-value/end.toml) | `open` | [`kk:t712-chrchar-surrogate`](../texts/t712-chrchar-surrogate/entry.toml) | 1 + default |
| [`c1322-json2string-entry-alone`](c1322-json2string-entry-alone/end.toml) | `open` | [`kk:t795-json2string-non-json-term`](../texts/t795-json2string-non-json-term/entry.toml) | 1 + default |
| [`c1470-kdgaps-t733-count-overlap`](c1470-kdgaps-t733-count-overlap/end.toml) | `open` | [`kk:t733-string-count-overlap`](../texts/t733-string-count-overlap/entry.toml) | 1 + default |
| [`c1510-buffer-hooks-values`](c1510-buffer-hooks-values/end.toml) | `finals` | [`kk:t474-stringbuffer-modules`](../texts/t474-stringbuffer-modules/entry.toml) | 1 |
| [`c1511-buffer-one-content`](c1511-buffer-one-content/end.toml) | `finals` | [`kk:t474-stringbuffer-modules`](../texts/t474-stringbuffer-modules/entry.toml) | 1 |
| [`c1512-buffer-two-contents`](c1512-buffer-two-contents/end.toml) | `finals` | [`kk:t474-stringbuffer-modules`](../texts/t474-stringbuffer-modules/entry.toml) | 1 |
| [`c1513-buffer-between-steps`](c1513-buffer-between-steps/end.toml) | `finals` | [`kk:t474-stringbuffer-modules`](../texts/t474-stringbuffer-modules/entry.toml) | 1 |
| [`c205-strslice-t171-substr-empty`](c205-strslice-t171-substr-empty/end.toml) | `open` | [`kk:t171-substr-empty-range`](../texts/t171-substr-empty-range/entry.toml) | 1 + default |
| [`c208-strslice-t171-substr-edges`](c208-strslice-t171-substr-edges/end.toml) | `finals` | [`kk:t171-substr-empty-range`](../texts/t171-substr-empty-range/entry.toml) | 1 |
| [`c260-strslice-t245-rfind-direction`](c260-strslice-t245-rfind-direction/end.toml) | `open` | [`kk:t245-rfind-direction`](../texts/t245-rfind-direction/entry.toml) | 1 + default |
| [`c263-strslice-t172-rfind-past`](c263-strslice-t172-rfind-past/end.toml) | `open` | [`kk:t245-rfind-direction`](../texts/t245-rfind-direction/entry.toml) | 1 + default |
| [`c264-strslice-t176-replaceall-empty`](c264-strslice-t176-replaceall-empty/end.toml) | `open` | [`kk:t176-count-empty-needle`](../texts/t176-count-empty-needle/entry.toml) | 1 + default |
| [`c269-strslice-rfind-neg`](c269-strslice-rfind-neg/end.toml) | `open` | [`kk:t494-rfind-out-of-range`](../texts/t494-rfind-out-of-range/entry.toml) | 1 + default |
| [`c270-strslice-t172-rfindchar-past`](c270-strslice-t172-rfindchar-past/end.toml) | `open` | [`kk:t245-rfind-direction`](../texts/t245-rfind-direction/entry.toml) | 1 + default |
| [`c271-strslice-rfindchar-neg`](c271-strslice-rfindchar-neg/end.toml) | `open` | [`kk:t494-rfind-out-of-range`](../texts/t494-rfind-out-of-range/entry.toml) | 1 + default |
| [`c272-strslice-rfind-empty-needle`](c272-strslice-rfind-empty-needle/end.toml) | `open` | [`kk:t245-rfind-direction`](../texts/t245-rfind-direction/entry.toml) | 1 + default |
| [`c275-strslice-t245-rfindchar-length`](c275-strslice-t245-rfindchar-length/end.toml) | `open` | [`kk:t245-rfind-direction`](../texts/t245-rfind-direction/entry.toml) | 1 + default |
| [`c279-strslice-search-at-length`](c279-strslice-search-at-length/end.toml) | `open` | [`kk:t245-rfind-direction`](../texts/t245-rfind-direction/entry.toml) | 1 + default |
| [`c301-bytesslice-g10-bytes-end`](c301-bytesslice-g10-bytes-end/end.toml) | `finals` | [`kk:t180-int2bytes-length`](../texts/t180-int2bytes-length/entry.toml) | 1 |
| [`c302-bytesslice-t445-bytes2int-zero`](c302-bytesslice-t445-bytes2int-zero/end.toml) | `finals` | [`kk:t720-bytes-empty-length-concat-reverse`](../texts/t720-bytes-empty-length-concat-reverse/entry.toml) | 1 + default |
| [`c303-bytesslice-t178-replaceat-end`](c303-bytesslice-t178-replaceat-end/end.toml) | `open` | [`kk:t178-replaceat-end-bound`](../texts/t178-replaceat-end-bound/entry.toml) | 1 + default |
| [`c307-bytesslice-memset-host`](c307-bytesslice-memset-host/end.toml) | `finals` | [`kk:t180-int2bytes-length`](../texts/t180-int2bytes-length/entry.toml) | 1 |
| [`c308-bytesslice-t477-bytes2hex-host`](c308-bytesslice-t477-bytes2hex-host/end.toml) | `finals` | [`kk:t180-int2bytes-length`](../texts/t180-int2bytes-length/entry.toml) | 1 + default |
| [`c309-bytesslice-t477-bytes2hex-letter`](c309-bytesslice-t477-bytes2hex-letter/end.toml) | `finals` | [`kk:t180-int2bytes-length`](../texts/t180-int2bytes-length/entry.toml) | 1 + default |
| [`c3521-kdhours1-t477-bytes2hex-letter-read`](c3521-kdhours1-t477-bytes2hex-letter-read/end.toml) | `finals` | [`kk:t180-int2bytes-length`](../texts/t180-int2bytes-length/entry.toml) | 1 |
| [`c3973-bytesend-t835-escapes`](c3973-bytesend-t835-escapes/end.toml) | `finals` | [`kk:t180-int2bytes-length`](../texts/t180-int2bytes-length/entry.toml) | 1 |
| [`c4171-kdjsonk-t838-byte-order-mark`](c4171-kdjsonk-t838-byte-order-mark/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4172-kdjsonk-t838-object-commas`](c4172-kdjsonk-t838-object-commas/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4173-kdjsonk-t838-one-value`](c4173-kdjsonk-t838-one-value/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4174-kdjsonk-t838-leading-zero`](c4174-kdjsonk-t838-leading-zero/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4175-kdjsonk-t838-fraction-exponent`](c4175-kdjsonk-t838-fraction-exponent/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4176-kdjsonk-t838-control-character`](c4176-kdjsonk-t838-control-character/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4177-kdjsonk-t838-escapes`](c4177-kdjsonk-t838-escapes/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4178-kdjsonk-t838-literal-names-nesting`](c4178-kdjsonk-t838-literal-names-nesting/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4179-kdjsonk-t838-nested-infinity`](c4179-kdjsonk-t838-nested-infinity/end.toml) | `finals` | [`kk:t838-string2json-valid-text-grammar`](../texts/t838-string2json-valid-text-grammar/entry.toml) | 1 |
| [`c4240-h2none3-t175-replace-negative-written-one-value`](c4240-h2none3-t175-replace-negative-written-one-value/end.toml) | `open` | [`kk:t175-replace-negative-count`](../texts/t175-replace-negative-count/entry.toml) | 1 + default |
| [`c4243-h2none3-t450-memset-value-written-one-value`](c4243-h2none3-t450-memset-value-written-one-value/end.toml) | `open` | [`kk:t450-memset-value-range`](../texts/t450-memset-value-range/entry.toml) | 1 + default |
| [`c4248-h2none5-t447-memset-negative-start-written-one-value`](c4248-h2none5-t447-memset-negative-start-written-one-value/end.toml) | `open` | [`kk:t447-replaceat-memset-negative-start`](../texts/t447-replaceat-memset-negative-start/entry.toml) | 1 + default |
| [`c4249-h2none5-t179-memset-bounds-written-one-value`](c4249-h2none5-t179-memset-bounds-written-one-value/end.toml) | `open` | [`kk:t179-memset-bounds`](../texts/t179-memset-bounds/entry.toml) | 1 + default |
| [`c4254-h2none5-t460-memset-negative-count-written-one-value`](c4254-h2none5-t460-memset-negative-count-written-one-value/end.toml) | `open` | [`kk:t460-memset-negative-count`](../texts/t460-memset-negative-count/entry.toml) | 1 + default |
| [`c4255-h2none5-t478-memset-empty-value-written-one-value`](c4255-h2none5-t478-memset-empty-value-written-one-value/end.toml) | `open` | [`kk:t478-memset-empty-in-range`](../texts/t478-memset-empty-in-range/entry.toml) | 1 + default |
| [`c4275-kdjsonk-t803-subsort-only-string2json`](c4275-kdjsonk-t803-subsort-only-string2json/end.toml) | `finals` | [`kk:t803-json-sort-subsort-only`](../texts/t803-json-sort-subsort-only/entry.toml) | 1 |
| [`c542-bytes3-t459-memset-empty-end`](c542-bytes3-t459-memset-empty-end/end.toml) | `open` | [`kk:t459-memset-empty-off-range`](../texts/t459-memset-empty-off-range/entry.toml) | 1 + default |
| [`c543-bytes3-t459-memset-empty-off`](c543-bytes3-t459-memset-empty-off/end.toml) | `open` | [`kk:t459-memset-empty-off-range`](../texts/t459-memset-empty-off-range/entry.toml) | 1 + default |
| [`c544-bytes3-t181-pad-fewest`](c544-bytes3-t181-pad-fewest/end.toml) | `open` | [`kk:t181-pad-at-least`](../texts/t181-pad-at-least/entry.toml) | 1 + default |
| [`c5440-kdhooktotal-t802-chr-surrogate-point-one-value`](c5440-kdhooktotal-t802-chr-surrogate-point-one-value/end.toml) | `open` | [`kk:t712-chrchar-surrogate`](../texts/t712-chrchar-surrogate/entry.toml) | 1 + default |
| [`c545-bytes3-t461-latin1`](c545-bytes3-t461-latin1/end.toml) | `finals` | [`kk:t180-int2bytes-length`](../texts/t180-int2bytes-length/entry.toml) | 1 |
| [`c562-strslice-t186-replace-empty-description`](c562-strslice-t186-replace-empty-description/end.toml) | `open` | [`kk:t186-replace-empty-needle`](../texts/t186-replace-empty-needle/entry.toml) | 1 + default |
| [`c563-strslice-t186-replace-empty-rest`](c563-strslice-t186-replace-empty-rest/end.toml) | `open` | [`kk:t186-replace-empty-needle`](../texts/t186-replace-empty-needle/entry.toml) | 1 + default |
| [`c5700-n1c-t171-substr-empty-inside`](c5700-n1c-t171-substr-empty-inside/end.toml) | `open` | [`kk:t171-substr-empty-range`](../texts/t171-substr-empty-range/entry.toml) | 1 + default |
| [`c5701-n1c-t176-count-empty-inside`](c5701-n1c-t176-count-empty-inside/end.toml) | `open` | [`kk:t176-count-empty-needle`](../texts/t176-count-empty-needle/entry.toml) | 1 + default |
| [`c5702-n1c-t733-count-overlap-inside`](c5702-n1c-t733-count-overlap-inside/end.toml) | `open` | [`kk:t733-string-count-overlap`](../texts/t733-string-count-overlap/entry.toml) | 1 + default |
| [`c5732-n1c-t495-described-inside`](c5732-n1c-t495-described-inside/end.toml) | `open` | [`kk:t495-bytes-foreign-enum-value`](../texts/t495-bytes-foreign-enum-value/entry.toml) | 1 + default |
| [`c5786-n1e-t444-unsigned-negative-length-bound`](c5786-n1e-t444-unsigned-negative-length-bound/end.toml) | `finals` | [`kk:t444-int2bytes-nolen-unsigned-negative`](../texts/t444-int2bytes-nolen-unsigned-negative/entry.toml) | 1 |
| [`c6199-kdjsonk-t475-jsons-subsort-string2json`](c6199-kdjsonk-t475-jsons-subsort-string2json/end.toml) | `finals` | [`kk:t475-json-string-conversions`](../texts/t475-json-string-conversions/entry.toml) | 1 |
| [`c770-strslice-t466-base2string-values`](c770-strslice-t466-base2string-values/end.toml) | `open` | [`kk:t466-string-int-conversions-off-syntax`](../texts/t466-string-int-conversions-off-syntax/entry.toml) | 1 + default |
| [`c7710-hooks4-length-mint-past-width-undeclared`](c7710-hooks4-length-mint-past-width-undeclared/end.toml) | `finals` | [`kk:t181-pad-at-least`](../texts/t181-pad-at-least/entry.toml) | 1 |
| [`c7719-hooks4-bytes-pad-right-past-host-box`](c7719-hooks4-bytes-pad-right-past-host-box/end.toml) | `finals` | [`kk:t181-pad-at-least`](../texts/t181-pad-at-least/entry.toml) | 1 |
| [`c7824-hooks5-pad-enough`](c7824-hooks5-pad-enough/end.toml) | `finals` | [`kk:t181-pad-at-least`](../texts/t181-pad-at-least/entry.toml) | 1 + default |
| [`c8041-ctlland-t538-signed-taken-length`](c8041-ctlland-t538-signed-taken-length/end.toml) | `open` | [`kk:t180-int2bytes-length`](../texts/t180-int2bytes-length/entry.toml) | 1 + default |
| [`c871-cases2-t731-string-ne-le-gt-ge`](c871-cases2-t731-string-ne-le-gt-ge/end.toml) | `finals` | [`kk:t731-string-ne-le-gt-ge`](../texts/t731-string-ne-le-gt-ge/entry.toml) | 1 |
| [`c872-cases2-t732-string-count-replace`](c872-cases2-t732-string-count-replace/end.toml) | `finals` | [`kk:t732-string-count-replace-ordinary`](../texts/t732-string-count-replace-ordinary/entry.toml) | 1 |
| [`c873-cases2-t721-bytes2int-nonempty`](c873-cases2-t721-bytes2int-nonempty/end.toml) | `finals` | [`kk:t721-bytes2int-nonempty`](../texts/t721-bytes2int-nonempty/entry.toml) | 1 + default |
| [`c9766-hostsize3-length-pad`](c9766-hostsize3-length-pad/end.toml) | `finals` | [`kk:t181-pad-at-least`](../texts/t181-pad-at-least/entry.toml) | 1 |
| [`c992-kdundesc-t296-total-unnamed`](c992-kdundesc-t296-total-unnamed/end.toml) | `finals` | [`kk:t530-string-category-directionality`](../texts/t530-string-category-directionality/entry.toml) | 1 |

</details>

## tokens

_21 controls._

<details>
<summary>Show all 21 `tokens` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c1008-kvar-token-sort`](c1008-kvar-token-sort/end.toml) | `finals` | [`kk:t742-kvar-sort`](../texts/t742-kvar-sort/entry.toml) | 1 |
| [`c1044-gram-string-literal-alone`](c1044-gram-string-literal-alone/end.toml) | `refused` | [`kk:t751-string-literal-pattern`](../texts/t751-string-literal-pattern/entry.toml) | 1 |
| [`c111-guard-hookless-items`](c111-guard-hookless-items/end.toml) | `finals` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 |
| [`c12416-attr-form-setvar-sort-dv-payload`](c12416-attr-form-setvar-sort-dv-payload/end.toml) | `open` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 + default |
| [`c12417-attr-form-setvar-sort-dv-sort-parameter`](c12417-attr-form-setvar-sort-dv-sort-parameter/end.toml) | `open` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 + default |
| [`c1261-str2tok-t529-hooked-values`](c1261-str2tok-t529-hooked-values/end.toml) | `finals` | [`kk:t529-string2token-hooked-sort`](../texts/t529-string2token-hooked-sort/entry.toml) | 1 |
| [`c1493-kdsubst-t476-substmany`](c1493-kdsubst-t476-substmany/end.toml) | `finals` | [`kk:t742-kvar-sort`](../texts/t742-kvar-sort/entry.toml) | 1 |
| [`c2140-t766-token-round-trip`](c2140-t766-token-round-trip/end.toml) | `finals` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 |
| [`c3503-assocstr-literal-axiom-unimported`](c3503-assocstr-literal-axiom-unimported/end.toml) | `finals` | [`kk:t751-string-literal-pattern`](../texts/t751-string-literal-pattern/entry.toml) | 1 |
| [`c3504-assocstr-literal-axiom-imported`](c3504-assocstr-literal-axiom-imported/end.toml) | `refused` | [`kk:t751-string-literal-pattern`](../texts/t751-string-literal-pattern/entry.toml) | 1 |
| [`c3506-alias-rec-literal-axiom`](c3506-alias-rec-literal-axiom/end.toml) | `refused` | [`kk:t751-string-literal-pattern`](../texts/t751-string-literal-pattern/entry.toml) | 1 |
| [`c3507-alias-literal-body`](c3507-alias-literal-body/end.toml) | `refused` | [`kk:t751-string-literal-pattern`](../texts/t751-string-literal-pattern/entry.toml) | 1 |
| [`c360-tokslice-hookless-value`](c360-tokslice-hookless-value/end.toml) | `open` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 + default |
| [`c361-tokslice-hookless-apart`](c361-tokslice-hookless-apart/end.toml) | `open` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 + default |
| [`c362-tokslice-token-hooks`](c362-tokslice-token-hooks/end.toml) | `open` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 + default |
| [`c5642-n2gap-token-hooks-fresh-id`](c5642-n2gap-token-hooks-fresh-id/end.toml) | `finals` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 |
| [`c5730-n1c-t766-junk-token-apart`](c5730-n1c-t766-junk-token-apart/end.toml) | `open` | [`kk:t766-token-sort-only-tokens`](../texts/t766-token-sort-only-tokens/entry.toml) | 1 + default |
| [`c5731-n1c-t529-string2token-inside`](c5731-n1c-t529-string2token-inside/end.toml) | `finals` | [`kk:t529-string2token-hooked-sort`](../texts/t529-string2token-hooked-sort/entry.toml) | 1 |
| [`c6260-latent6-simp-literal-axiom-claim`](c6260-latent6-simp-literal-axiom-claim/end.toml) | `finals` | [`kk:t751-string-literal-pattern`](../texts/t751-string-literal-pattern/entry.toml) | 1 |
| [`c8047-ctlland-unstated-tok-at-most-ticket`](c8047-ctlland-unstated-tok-at-most-ticket/end.toml) | `open` | [`kk:t529-string2token-hooked-sort`](../texts/t529-string2token-hooked-sort/entry.toml) | 1 + default |
| [`c8822-normread-token-digits`](c8822-normread-token-digits/end.toml) | `open` | [`kk:t440-hookless-token-dv`](../texts/t440-hookless-token-dv/entry.toml) | 1 + default |

</details>

## validity

_91 controls._

<details>
<summary>Show all 91 `validity` controls</summary>

| Control | End Kind | Primary Ruling | Variants |
|---|---|---|---:|
| [`c10307-held-dv-mint-wits-inside`](c10307-held-dv-mint-wits-inside/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c1041-gram-assoc-chain`](c1041-gram-assoc-chain/end.toml) | `finals` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c1043-gram-comments`](c1043-gram-comments/end.toml) | `finals` | [`kk:t106-kore-comments`](../texts/t106-kore-comments/entry.toml) | 1 |
| [`c10451-held-dv-forall-sort-instance-stated`](c10451-held-dv-forall-sort-instance-stated/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c10512-judge-alias-erratum-unit-split`](c10512-judge-alias-erratum-unit-split/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c12411-attr-form-domain-values-token-twin`](c12411-attr-form-domain-values-token-twin/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c12412-attr-form-domain-values-token-payload`](c12412-attr-form-domain-values-token-payload/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c12413-attr-form-domain-values-token-sort-parameter`](c12413-attr-form-domain-values-token-sort-parameter/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c12600-raw-line-break-literal-short`](c12600-raw-line-break-literal-short/end.toml) | `refused` | [`kk:t807-string-literal-control-character`](../texts/t807-string-literal-control-character/entry.toml) | 1 |
| [`c12601-raw-line-break-literal-640`](c12601-raw-line-break-literal-640/end.toml) | `refused` | [`kk:t807-string-literal-control-character`](../texts/t807-string-literal-control-character/entry.toml) | 1 |
| [`c12602-raw-line-break-literal-1280`](c12602-raw-line-break-literal-1280/end.toml) | `refused` | [`kk:t807-string-literal-control-character`](../texts/t807-string-literal-control-character/entry.toml) | 1 |
| [`c12603-raw-line-break-literal-4096`](c12603-raw-line-break-literal-4096/end.toml) | `refused` | [`kk:t807-string-literal-control-character`](../texts/t807-string-literal-control-character/entry.toml) | 1 |
| [`c12604-raw-tab-literal-beside-long-printable`](c12604-raw-tab-literal-beside-long-printable/end.toml) | `refused` | [`kk:t807-string-literal-control-character`](../texts/t807-string-literal-control-character/entry.toml) | 1 |
| [`c12605-raw-tab-literal-alone`](c12605-raw-tab-literal-alone/end.toml) | `refused` | [`kk:t807-string-literal-control-character`](../texts/t807-string-literal-control-character/entry.toml) | 1 |
| [`c12606-raw-non-ascii-beside-line-break-long`](c12606-raw-non-ascii-beside-line-break-long/end.toml) | `refused` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c12610-alias-siblings-over-recursive-eighteen`](c12610-alias-siblings-over-recursive-eighteen/end.toml) | `open` | [`kk:t481-recursive-alias`](../texts/t481-recursive-alias/entry.toml) | 1 + default |
| [`c12611-alias-diamonds-over-recursive-eighteen`](c12611-alias-diamonds-over-recursive-eighteen/end.toml) | `open` | [`kk:t481-recursive-alias`](../texts/t481-recursive-alias/entry.toml) | 1 + default |
| [`c12803-hook-form-sort-two-strings-dv`](c12803-hook-form-sort-two-strings-dv/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c12930-pow-negative-base-half`](c12930-pow-negative-base-half/end.toml) | `unsupported` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c12931-pow-negative-base-quarter`](c12931-pow-negative-base-quarter/end.toml) | `unsupported` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c12932-pow-negative-base-three-quarters`](c12932-pow-negative-base-three-quarters/end.toml) | `unsupported` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c12934-pow-negative-base-half-small-format`](c12934-pow-negative-base-half-small-format/end.toml) | `unsupported` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c12935-pow-negative-base-half-in-step`](c12935-pow-negative-base-half-in-step/end.toml) | `unsupported` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c12936-integral-zero-wide-format`](c12936-integral-zero-wide-format/end.toml) | `finals` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c12965-kore-lean-discarded-set-formal-alias`](c12965-kore-lean-discarded-set-formal-alias/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c12966-kore-lean-element-drop-macro-chain`](c12966-kore-lean-element-drop-macro-chain/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c12967-kore-lean-diagonal-alias-top-arg`](c12967-kore-lean-diagonal-alias-top-arg/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c1332-g-string-literal-raw-character`](c1332-g-string-literal-raw-character/end.toml) | `refused` | [`kk:t807-string-literal-control-character`](../texts/t807-string-literal-control-character/entry.toml) | 1 |
| [`c1582-mintwidth-t800-marks-slice`](c1582-mintwidth-t800-marks-slice/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c1583-mintwidth-t800-marks-instance`](c1583-mintwidth-t800-marks-instance/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c1584-mintwidth-t800-marks-binary`](c1584-mintwidth-t800-marks-binary/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c1914-kdt691-assoc-no-operand`](c1914-kdt691-assoc-no-operand/end.toml) | `refused` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c1915-kdt691k-assoc-one-operand`](c1915-kdt691k-assoc-one-operand/end.toml) | `finals` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c1916-kdt691k2-assoc-one-operand-param-count`](c1916-kdt691k2-assoc-one-operand-param-count/end.toml) | `refused` | [`kk:t412-ill-sorted-application`](../texts/t412-ill-sorted-application/entry.toml) | 1 |
| [`c1917-kdt691k2-assoc-one-operand-undeclared-symbol`](c1917-kdt691k2-assoc-one-operand-undeclared-symbol/end.toml) | `refused` | [`kk:t417-undeclared-use`](../texts/t417-undeclared-use/entry.toml) | 1 |
| [`c1918-kdt691k2-assoc-one-operand-undeclared-sort`](c1918-kdt691k2-assoc-one-operand-undeclared-sort/end.toml) | `refused` | [`kk:t417-undeclared-use`](../texts/t417-undeclared-use/entry.toml) | 1 |
| [`c1919-kdt691k2-assoc-one-operand-alias-side`](c1919-kdt691k2-assoc-one-operand-alias-side/end.toml) | `finals` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c1920-kdt691alias-assoc-one-operand-alias-head`](c1920-kdt691alias-assoc-one-operand-alias-head/end.toml) | `finals` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c1921-kdt691alias-assoc-one-operand-alias-unapplied`](c1921-kdt691alias-assoc-one-operand-alias-unapplied/end.toml) | `finals` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c1922-kdt691alias-assoc-one-operand-alias-param-count`](c1922-kdt691alias-assoc-one-operand-alias-param-count/end.toml) | `refused` | [`kk:t412-ill-sorted-application`](../texts/t412-ill-sorted-application/entry.toml) | 1 |
| [`c1923-kdt691alias-assoc-one-operand-alias-undeclared-sort`](c1923-kdt691alias-assoc-one-operand-alias-undeclared-sort/end.toml) | `refused` | [`kk:t417-undeclared-use`](../texts/t417-undeclared-use/entry.toml) | 1 |
| [`c35-h0b-int-add-sort`](c35-h0b-int-add-sort/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c3500-assocstr-right-chain-mixed-sorts`](c3500-assocstr-right-chain-mixed-sorts/end.toml) | `finals` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c3501-assocstr-left-chain-mixed-sorts-ill`](c3501-assocstr-left-chain-mixed-sorts-ill/end.toml) | `refused` | [`kk:t412-ill-sorted-application`](../texts/t412-ill-sorted-application/entry.toml) | 1 |
| [`c3502-assocstr-chain-start-lhs`](c3502-assocstr-chain-start-lhs/end.toml) | `finals` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c3505-alias-chain-start-rule`](c3505-alias-chain-start-rule/end.toml) | `finals` | [`kk:t691-assoc-chain`](../texts/t691-assoc-chain/entry.toml) | 1 |
| [`c4058-audit7-judge-alias-ground-arg`](c4058-audit7-judge-alias-ground-arg/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c4059-audit7-t397-functional-unit-apart`](c4059-audit7-t397-functional-unit-apart/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c4150-audit7-t464-total-unit-apart`](c4150-audit7-t464-total-unit-apart/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c4370-valid1a-claim-sort-param-count`](c4370-valid1a-claim-sort-param-count/end.toml) | `refused` | [`kk:t412-ill-sorted-application`](../texts/t412-ill-sorted-application/entry.toml) | 1 |
| [`c4450-alias-fixpoint-other-sort`](c4450-alias-fixpoint-other-sort/end.toml) | `refused` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c4560-gateread2-t413-inj-basis-written`](c4560-gateread2-t413-inj-basis-written/end.toml) | `finals` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c4561-gateread2-t413-inj-arg-bottom-nomodel`](c4561-gateread2-t413-inj-arg-bottom-nomodel/end.toml) | `nomodel` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c470-inj-same-sort-not-identity`](c470-inj-same-sort-not-identity/end.toml) | `finals` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c5327-probec3-nojunk-bare-dv-kept-nomodel`](c5327-probec3-nojunk-bare-dv-kept-nomodel/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c5405-t396nj2-nojunk-dv-arg-onto-nomodel`](c5405-t396nj2-nojunk-dv-arg-onto-nomodel/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c5640-n2gap-import-imported-rule`](c5640-n2gap-import-imported-rule/end.toml) | `finals` | [`kk:t462-requested-module-absent`](../texts/t462-requested-module-absent/entry.toml) | 1 |
| [`c5801-n1wit-t829-marks-width-signed`](c5801-n1wit-t829-marks-width-signed/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c5810-boundalias-t100-alias-erratum-step`](c5810-boundalias-t100-alias-erratum-step/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c5880-t691-start-no-operand`](c5880-t691-start-no-operand/end.toml) | `refused` | [`kk:t463-start-not-valid-pattern`](../texts/t463-start-not-valid-pattern/entry.toml) | 1 |
| [`c5881-t419-alias-left-other-head`](c5881-t419-alias-left-other-head/end.toml) | `refused` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c5882-t691-nonbinary-head-param-count-alias`](c5882-t691-nonbinary-head-param-count-alias/end.toml) | `refused` | [`kk:t412-ill-sorted-application`](../texts/t412-ill-sorted-application/entry.toml) | 1 |
| [`c5883-t419-alias-left-other-sort-args`](c5883-t419-alias-left-other-sort-args/end.toml) | `refused` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c5884-t419-alias-left-sort-params-held`](c5884-t419-alias-left-sort-params-held/end.toml) | `finals` | [`kk:t419-alias-sentence`](../texts/t419-alias-sentence/entry.toml) | 1 |
| [`c650-alias-recursive-start`](c650-alias-recursive-start/end.toml) | `open` | [`kk:t481-recursive-alias`](../texts/t481-recursive-alias/entry.toml) | 1 + default |
| [`c651-alias-recursive-beside-fixpoint`](c651-alias-recursive-beside-fixpoint/end.toml) | `refused` | [`kk:t481-recursive-alias`](../texts/t481-recursive-alias/entry.toml) | 1 |
| [`c6942-mintcensus-t463-start-raw-literal-unused-alias-argument`](c6942-mintcensus-t463-start-raw-literal-unused-alias-argument/end.toml) | `refused` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c6950-mintcensus3-t463-start-binder-unused-alias-argument`](c6950-mintcensus3-t463-start-binder-unused-alias-argument/end.toml) | `refused` | [`kk:t463-start-not-valid-pattern`](../texts/t463-start-not-valid-pattern/entry.toml) | 1 |
| [`c6951-mintcensus3-t492-start-raw-literal-expansion-stop`](c6951-mintcensus3-t492-start-raw-literal-expansion-stop/end.toml) | `refused` | [`kk:t492-raw-non-ascii-literal`](../texts/t492-raw-non-ascii-literal/entry.toml) | 1 |
| [`c7120-keeps2-parametric-instance-result-collapse-over-make`](c7120-keeps2-parametric-instance-result-collapse-over-make/end.toml) | `finals` | [`kk:t753-sentence-kinds-definition`](../texts/t753-sentence-kinds-definition/entry.toml) | 1 |
| [`c7125-keeps2-held-dv-sort-instance-stated`](c7125-keeps2-held-dv-sort-instance-stated/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c7136-readord3-claim-dv-no-occurrence`](c7136-readord3-claim-dv-no-occurrence/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c7606-endkind-ref-t481-claim-only`](c7606-endkind-ref-t481-claim-only/end.toml) | `finals` | [`kk:t481-recursive-alias`](../texts/t481-recursive-alias/entry.toml) | 1 |
| [`c7712-hooks4-rangemap-key-self-injection`](c7712-hooks4-rangemap-key-self-injection/end.toml) | `finals` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c7713-hooks4-rangemap-remove-all-off-relation`](c7713-hooks4-rangemap-remove-all-off-relation/end.toml) | `finals` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c7754-naming2-v01-schema-lower-places-differ`](c7754-naming2-v01-schema-lower-places-differ/end.toml) | `finals` | [`kk:t418-variable-binding`](../texts/t418-variable-binding/entry.toml) | 1 |
| [`c7755-naming2-v01-schema-lower-places-same`](c7755-naming2-v01-schema-lower-places-same/end.toml) | `finals` | [`kk:t418-variable-binding`](../texts/t418-variable-binding/entry.toml) | 1 |
| [`c7822-hooks5-empty-payload`](c7822-hooks5-empty-payload/end.toml) | `finals` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c7842-naming3-r7a02-schema-reverse-edge`](c7842-naming3-r7a02-schema-reverse-edge/end.toml) | `finals` | [`kk:t418-variable-binding`](../texts/t418-variable-binding/entry.toml) | 1 |
| [`c8012-ctlland-t397-functional-instance-off-relation-inj-unread`](c8012-ctlland-t397-functional-instance-off-relation-inj-unread/end.toml) | `open` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 + default |
| [`c82-mainmod-t462-module-absent`](c82-mainmod-t462-module-absent/end.toml) | `refused` | [`kk:t462-requested-module-absent`](../texts/t462-requested-module-absent/entry.toml) | 1 |
| [`c8663-burn-coll-other-empty-image`](c8663-burn-coll-other-empty-image/end.toml) | `finals` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c8761-host-ite-other-image`](c8761-host-ite-other-image/end.toml) | `finals` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c8762-host-ite-unknown-image`](c8762-host-ite-unknown-image/end.toml) | `finals` | [`kk:t413-inj-no-subsort-pair`](../texts/t413-inj-no-subsort-pair/entry.toml) | 1 |
| [`c8842-normread2-invalid-start`](c8842-normread2-invalid-start/end.toml) | `refused` | [`kk:t463-start-not-valid-pattern`](../texts/t463-start-not-valid-pattern/entry.toml) | 1 |
| [`c92-alias-recursive`](c92-alias-recursive/end.toml) | `open` | [`kk:t481-recursive-alias`](../texts/t481-recursive-alias/entry.toml) | 1 + default |
| [`c9432-mint-literal-sort-variable-rule`](c9432-mint-literal-sort-variable-rule/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c9433-mint-literal-sort-variable-rule-same`](c9433-mint-literal-sort-variable-rule-same/end.toml) | `open` | [`kk:t815-dv-outside-domain`](../texts/t815-dv-outside-domain/entry.toml) | 1 + default |
| [`c9466-duplicate-equations-renamed`](c9466-duplicate-equations-renamed/end.toml) | `finals` | [`kk:t418-variable-binding`](../texts/t418-variable-binding/entry.toml) | 1 + default |
| [`c95-alias-validity-undecided`](c95-alias-validity-undecided/end.toml) | `finals` | [`kk:t832-alias-fixpoint-right-side`](../texts/t832-alias-fixpoint-right-side/entry.toml) | 1 |
| [`c96-alias-recursive-unread`](c96-alias-recursive-unread/end.toml) | `open` | [`kk:t481-recursive-alias`](../texts/t481-recursive-alias/entry.toml) | 1 + default |

</details>
